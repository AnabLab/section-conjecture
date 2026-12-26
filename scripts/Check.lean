import SectionConjecture

/-!
# Repository checks run by CI (`lake env lean scripts/Check.lean`)

1. **Axioms.** Every declaration of the project may depend only on `propext`,
   `Classical.choice`, `Quot.sound` and, while work is in progress, `sorryAx`.
   Any other axiom fails the check.
2. **Open goals.** Writes the declarations whose own proof or body uses
   `sorry` to `.lake/check/sorries.json` (name, file, line, docstring, kind, binder
   names of the statement)
   and `.lake/check/tasks.lock` (name, hash of the statement, kind, a hash
   of the statement together with every definition of this project it uses,
   transitively, and the same hash without proofs and without the names of
   auxiliary constants).
   CI uses them to keep one GitHub issue per open goal, and to
   reject a pull request that changes what an open goal says.
3. **Frozen statements.** Writes hashes of the frozen interfaces to
   `.lake/check/interfaces.lock`; CI compares it with `scripts/interfaces.lock`.
   The roots are listed in `scripts/interfaces.txt`. For each root, the type is
   hashed, and every definition, structure or inductive of the project used in
   it is hashed with its body, transitively. Proving a theorem does not change
   the lock; changing a frozen statement or a definition it uses does.
4. **All declarations.** Writes module, kind, hash, name and the hash without
   proofs and without the names of auxiliary constants of every declaration to
   `.lake/check/decls.lock`. CI uses it to recognize pull requests that only add
   proofs (`scripts/classify-pr.py`).
5. **Open goals that the main result uses.** Only when every file is checked (not with
   `CHECK_MODULES`): the open goals that `neededRoots` use, transitively, through statements,
   bodies and constructors. Writes them to `.lake/check/needed.txt` and marks the entries of
   `sorries.json` with `"needed"`; the dashboard shows them. Information only: if a root is missing
   or the walk fails, the check prints a line and goes on, and it never fails because of this.
-/

open Lean Elab Command

namespace SectionConjecture.Check

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

/-- `env.header.moduleNames` is recomputed at every use, so read it once. -/
structure Ctx where
  env : Environment
  moduleNames : Array Name
  /-- Whether the module with this index belongs to the project. -/
  project : Array Bool

def mkCtx (env : Environment) : Ctx :=
  let names := env.header.moduleNames
  { env, moduleNames := names, project := names.map (`SectionConjecture).isPrefixOf }

def Ctx.inProject (c : Ctx) (n : Name) : Bool :=
  match c.env.getModuleIdxFor? n with
  | some idx => c.project.getD idx.toNat false
  | none => false

/-- The constants of the project. Going through all constants of `env` instead takes minutes in CI:
there are millions, and their files don't fit into the runner's memory. -/
def Ctx.constants (c : Ctx) : Array (Name × ConstantInfo) := Id.run do
  let mut out := #[]
  for h : i in [0:c.env.header.moduleData.size] do
    if c.project.getD i false then
      for n in c.env.header.moduleData[i].constNames do
        if c.env.getModuleIdxFor? n == some i then
          if let some ci := c.env.constants.map₁[n]? then out := out.push (n, ci)
  return out

def Ctx.moduleOf (c : Ctx) (n : Name) : Name :=
  match c.env.getModuleIdxFor? n with
  | some idx => c.moduleNames.getD idx.toNat .anonymous
  | none => .anonymous

/-- The body of a definition, theorem or opaque constant. -/
def valueOf? : ConstantInfo → Option Expr
  | .defnInfo d => some d.value
  | .thmInfo t => some t.value
  | .opaqueInfo o => some o.value
  | _ => none

/-- The types of the constructors of an inductive type: for a structure, its
fields. They are part of the meaning of the type, like the body of a definition. -/
def ctorTypes (env : Environment) : ConstantInfo → List Expr
  | .inductInfo i => i.ctors.filterMap fun c => (env.find? c).map (·.type)
  | _ => []

/-- Constants used by the statement of `n`, and by its body (or constructors)
unless it is a theorem. -/
def interfaceDeps (env : Environment) (ci : ConstantInfo) : NameSet :=
  let s := ci.type.getUsedConstantsAsSet
  let s := (ctorTypes env ci).foldl (fun s e => s.union e.getUsedConstantsAsSet) s
  match ci with
  | .thmInfo _ => s
  | _ => match valueOf? ci with
    | some v => s.union v.getUsedConstantsAsSet
    | none => s

partial def closure (ctx : Ctx) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: todo, seen =>
    if seen.contains n || !ctx.inProject n then closure ctx todo seen else
    match ctx.env.find? n with
    | none => closure ctx todo seen
    | some ci =>
      let deps := (interfaceDeps ctx.env ci).toList
      -- constructors, recursors and projections are covered by their inductive
      closure ctx (deps ++ todo) (seen.insert n)

def hashOf (env : Environment) (ci : ConstantInfo) : UInt64 :=
  match ci with
  | .thmInfo _ => hash ci.type
  | _ => (ctorTypes env ci).foldl (fun h e => mixHash h (hash e))
      (mixHash (hash ci.type) (hash (valueOf? ci)))

/-- Auxiliary constants that Lean generates for a declaration (`_proof_1`,
`match_1`, ...). They belong to the declaration that uses them. -/
def isAux (n : Name) : Bool :=
  ((privateToUserName? n).getD n).isInternalDetail

/-- `hashOf`, together with the auxiliary constants the declaration uses. -/
partial def fullHash (ctx : Ctx) (n : Name) : UInt64 :=
  let env := ctx.env
  let rec go (todo : List Name) (seen : NameSet) : NameSet :=
    match todo with
    | [] => seen
    | m :: todo =>
      match env.find? m with
      | none => go todo seen
      | some ci =>
        let next := (interfaceDeps env ci).toList.filter fun d =>
          isAux d && ctx.inProject d && !seen.contains d
        go (next ++ todo) (next.foldl (·.insert ·) seen)
  let aux := (go [n] {}).toList.toArray.qsort Name.lt
  match env.find? n with
  | none => 0
  | some ci => aux.foldl (init := hashOf env ci) fun h m =>
      match env.find? m with
      | some c => mixHash h (mixHash (hash m) (hashOf env c))
      | none => h

/-- What the stable hashes have computed so far: for an auxiliary constant its stable name, for
another constant of this project the hash of what it says; and which constants it uses. -/
structure Cache where
  aux : Std.HashMap Name (Name × Array Name) := {}
  meaning : Std.HashMap Name (UInt64 × Array Name) := {}

/-- `e` with one fixed constant for every term that applies a theorem. Such a term is a proof, and any
two proofs of the same proposition are equal, so `e` says the same whichever proof stands there. The
proposition itself is fixed by the rest of `e`. Without this, a new import can seem to change a
statement: Lean then finds the instance of a class like `CompletableTopField` by another theorem. -/
def eraseProofs (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t.getAppFn with
    | .const n _ => match env.find? n with
      | some (.thmInfo _) => some (.const `proof [])
      | _ => none
    | _ => none

/-- Written before the stable hashes. Hashes are compared only if this is the same, so change it
whenever the stable hash is computed in another way. -/
def stableVersion : String := "2:"

mutual

/-- Hash of `es` without their proofs, and the constants that they use. Auxiliary definitions of this
project have their stable names in it, and count as the constants that they use themselves. -/
partial def stableExprs (ctx : Ctx) (es : List Expr) : StateM Cache (UInt64 × Array Name) := do
  let es := es.map (eraseProofs ctx.env)
  let mut names : NameMap Name := {}
  let mut used : NameSet := {}
  for n in es.foldl (fun s e => s.union e.getUsedConstantsAsSet) ({} : NameSet) do
    match ← stableAux ctx n with
    | some (id, l) => names := names.insert n id; used := l.foldl (·.insert ·) used
    | none => used := used.insert n
  let rename (e : Expr) : Expr := if names.isEmpty then e else e.replace fun
    | .const n us => (names.find? n).map (.const · us)
    | _ => none
  return (es.foldl (fun h e => mixHash h (hash (rename e))) 7, used.toArray)

/-- The stable name of an auxiliary definition (`match_1`) of this project: a hash of its type and
body. Lean shares these constants between the declarations of a file: a lemma added earlier in the
file can own one that a definition used to own, and the definition then names another constant
although it says the same. -/
partial def stableAux (ctx : Ctx) (n : Name) : StateM Cache (Option (Name × Array Name)) := do
  unless isAux n && ctx.inProject n do return none
  if let some r := (← get).aux[n]? then return some r
  let some (.defnInfo d) := ctx.env.find? n | return none
  -- a recursive definition keeps its name in its own body
  modify fun c => { c with aux := c.aux.insert n (n, #[]) }
  let (h, used) ← stableExprs ctx [d.type, d.value]
  let r := (Name.num `definition h.toNat, used)
  modify fun c => { c with aux := c.aux.insert n r }
  return some r

end

/-- Hash of what the constant `n` says (its type, the types of its constructors, and its body unless
it is a theorem), and the constants used there. -/
def meaning (ctx : Ctx) (n : Name) (ci : ConstantInfo) : StateM Cache (UInt64 × Array Name) := do
  if let some r := (← get).meaning[n]? then return r
  let body := if ci.isTheorem then [] else (valueOf? ci).toList
  let r ← stableExprs ctx (ci.type :: ctorTypes ctx.env ci ++ body)
  modify fun c => { c with meaning := c.meaning.insert n r }
  return r

/-- Like `statementHash` and `fullHash`, but it does not depend on the names of shared helper proofs:
`h`, with what the constants of this project say that satisfy `p` and that `used` leads to. -/
partial def stableHash (ctx : Ctx) (p : Name → Bool) : UInt64 × Array Name → StateM Cache UInt64
  | (h, used) => do
    let rec go : List Name → NameMap UInt64 → StateM Cache (NameMap UInt64)
      | [], seen => return seen
      | n :: todo, seen => do
        if seen.contains n || !p n || !ctx.inProject n then go todo seen else
        match ctx.env.find? n with
        | none => go todo seen
        | some ci =>
          let (k, l) ← meaning ctx n ci
          go (l.toList ++ todo) (seen.insert n k)
    return (← go used.toList {}).foldl (init := h) fun h n k => mixHash h (mixHash (hash n) k)

/-- Hash of the statement of `n` and of every definition of this project that
the statement uses, transitively. -/
def statementHash (ctx : Ctx) (ci : ConstantInfo) : UInt64 :=
  let env := ctx.env
  let deps := closure ctx ci.type.getUsedConstants.toList {}
  (deps.toList.toArray.qsort Name.lt).foldl (init := hash ci.type) fun h m =>
    match env.find? m with
    | some c => mixHash h (mixHash (hash m) (hashOf env c))
    | none => h

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def jsonEscape (s : String) : String :=
  (Json.str s).compress

/-- The roots for item 5: the main theorem and Part I's reduction to the logarithm bound. -/
def neededRoots : List Name :=
  [`SectionConjecture.section_conjecture, `SectionConjecture.section_conjecture_of_logBound]

/-- The constants of the project that `roots` use, transitively: through types, bodies (proofs
included) and the constructors of inductive types. Only constants in `sorryUsers`, those that depend
on `sorryAx` (item 1 found them), can lead to an open goal; the walk does not look into the others. -/
def usedConstants (ctx : Ctx) (sorryUsers : Std.HashSet Name) (roots : List Name) :
    Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !sorryUsers.contains n then continue
    let some ci := ctx.env.find? n | continue
    seen := seen.insert n
    let body := (valueOf? ci).map (·.getUsedConstants) |>.getD #[]
    let ctors := match ci with
      | .inductInfo i => i.ctors.toArray
      | _ => #[]
    for d in ci.type.getUsedConstants ++ body ++ ctors do
      unless seen.contains d do todo := todo.push d
  return seen

#eval show CommandElabM Unit from do
  let env ← getEnv
  let ctx := mkCtx env
  let all := ctx.constants
  let decls := all.filter fun (n, _) => !n.isInternal
  -- 1 and 2: axioms and sorries
  let mut bad : Array String := #[]
  let mut sorries : Array (Name × ConstantInfo) := #[]
  let mut sorryUsers : Std.HashSet Name := {}  -- for item 5
  for (n, _) in all do
    for a in ← liftCoreM <| collectAxioms n do
      unless allowedAxioms.contains a do
        bad := bad.push s!"{n} depends on axiom {a}"
      if a == ``sorryAx then sorryUsers := sorryUsers.insert n
  for (n, ci) in decls do
    if let some v := valueOf? ci then
      if v.getUsedConstants.contains ``sorryAx then
        sorries := sorries.push (n, ci)
  -- 3: frozen interfaces. With only some modules loaded (scripts/check.sh), a root may be missing.
  let part := ((← IO.getEnv "CHECK_MODULES").getD "") != ""
  let lines ← IO.FS.lines "scripts/interfaces.txt"
  let roots := lines.toList.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none else some l.toName
  for r in roots do
    unless part || env.contains r do bad := bad.push s!"interface root {r} does not exist"
  let frozen := closure ctx roots {}
  let lock := frozen.toList.map (fun n =>
      s!"{n} {(hashOf env (env.find? n).get!).toNat}") |>.toArray.qsort (· < ·)
  IO.FS.createDirAll ".lake/check"
  IO.FS.writeFile ".lake/check/interfaces.lock" (String.intercalate "\n" lock.toList ++ "\n")
  -- 5: open goals that the main result uses (information only)
  let mut needed : Option NameSet := none
  unless part do
    try
      let t0 ← IO.monoMsNow
      let missing := neededRoots.filter (!env.contains ·)
      if missing.isEmpty then
        let used := usedConstants ctx sorryUsers neededRoots
        let names := used.toArray.filter (fun n =>
          match (env.find? n).bind valueOf? with
          | some v => v.getUsedConstants.contains ``sorryAx
          | none => false) |>.qsort (·.toString < ·.toString)
        IO.FS.writeFile ".lake/check/needed.txt"
          (String.intercalate "\n" (names.toList.map toString) ++ "\n")
        needed := some (names.foldl (·.insert ·) {})
        logInfo m!"{names.size} open goals are used by {neededRoots} \
          ({(← IO.monoMsNow) - t0} ms)"
      else
        logInfo m!"open goals of the main result left out: {missing} not found"
    catch e =>
      logInfo m!"open goals of the main result left out: {e.toMessageData}"
  let sorted := sorries.qsort (·.1.toString < ·.1.toString)
  let mut entries : Array String := #[]
  let mut tasks : Array String := #[]
  let mut cache : Cache := {}
  for (n, ci) in sorted do
    let modName := ctx.moduleOf n
    let file := modName.toString.replace "." "/" ++ ".lean"
    let line := match ← liftCoreM (findDeclarationRanges? n) with
      | some r => r.range.pos.line
      | none => 0
    let doc := (← liftCoreM (findDocString? env n)).getD ""
    let h := (hash ci.type).toNat
    let kind := if ci.isTheorem then "theorem" else "definition"
    -- binder names of the elaborated type, for scripts/omitted-vars.py
    let binders ← liftTermElabM <| Meta.forallTelescope ci.type fun xs _ =>
      xs.mapM fun x => return jsonEscape (← x.fvarId!.getUserName).toString
    let (stable, c) := (stableExprs ctx [ci.type] >>= stableHash ctx fun _ => true).run cache
    cache := c
    tasks := tasks.push s!"{n} {h} {kind} {(statementHash ctx ci).toNat} {stableVersion}{stable.toNat}"
    let neededField := match needed with
      | some s => s!", \"needed\": {s.contains n}"
      | none => ""
    entries := entries.push <| "{" ++ s!"\"name\": {jsonEscape n.toString}, \"file\": {jsonEscape file}, \"line\": {line}, \"hash\": \"{h}\", \"kind\": {jsonEscape kind}, \"doc\": {jsonEscape doc}, \"binders\": [{String.intercalate ", " binders.toList}]{neededField}" ++ "}"
  IO.FS.writeFile ".lake/check/sorries.json"
    ("[\n" ++ String.intercalate ",\n" entries.toList ++ "\n]\n")
  IO.FS.writeFile ".lake/check/tasks.lock" (String.intercalate "\n" tasks.toList ++ "\n")
  -- 4: all declarations, except auxiliary ones (hashed with their users) and the lemmas that Lean
  -- writes itself in whatever file first needs them (`f.eq_1`, `f.congr_simp`, and as definitions
  -- the `splitter`s of `match`): what they say follows from the definition of `f`
  let mut declLines : Array String := #[]
  for (n, ci) in all do
    let written := isReservedName env n &&
      (ci matches .thmInfo _ || n matches .str _ "splitter")
    unless isAux n || written do
      let (stable, c) := (meaning ctx n ci >>= stableHash ctx isAux).run cache
      cache := c
      declLines := declLines.push
        s!"{ctx.moduleOf n}\t{kindOf ci}\t{(fullHash ctx n).toNat}\t{n}\t{stableVersion}{stable.toNat}"
  IO.FS.writeFile ".lake/check/decls.lock"
    (String.intercalate "\n" (declLines.qsort (· < ·)).toList ++ "\n")
  logInfo m!"{decls.size} declarations checked; {sorries.size} use sorry directly; \
    {lock.size} frozen interface entries"
  unless bad.isEmpty do
    throwError m!"check failed:\n{String.intercalate "\n" bad.toList}"

end SectionConjecture.Check
