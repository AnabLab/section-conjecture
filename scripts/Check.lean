import SectionConjecture

/-!
# Repository checks run by CI (`lake env lean scripts/Check.lean`)

1. **Axioms.** Every declaration of the project may depend only on `propext`,
   `Classical.choice`, `Quot.sound` and, while work is in progress, `sorryAx`.
   Any other axiom fails the check.
2. **Open goals.** Writes the declarations whose own proof or body uses
   `sorry` to `.lake/check/sorries.json` (name, file, line, docstring and the
   hash of the statement) and `.lake/check/tasks.lock` (name and statement
   hash, and whether it is a theorem or a definition). CI uses them to keep one GitHub issue per open goal, and to reject a
   pull request that changes the statement of an open goal.
3. **Frozen statements.** Writes hashes of the frozen interfaces to
   `.lake/check/interfaces.lock`; CI compares it with `scripts/interfaces.lock`.
   The roots are listed in `scripts/interfaces.txt`. For each root, the type is
   hashed, and every definition, structure or inductive of the project used in
   it is hashed with its body, transitively. Proving a theorem does not change
   the lock; changing a frozen statement or a definition it uses does.
-/

open Lean Elab Command

namespace SectionConjecture.Check

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`SectionConjecture).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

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

partial def closure (env : Environment) : List Name → NameSet → NameSet
  | [], seen => seen
  | n :: todo, seen =>
    if seen.contains n || !inProject env n then closure env todo seen else
    match env.find? n with
    | none => closure env todo seen
    | some ci =>
      let deps := (interfaceDeps env ci).toList
      -- constructors, recursors and projections are covered by their inductive
      closure env (deps ++ todo) (seen.insert n)

def hashOf (env : Environment) (ci : ConstantInfo) : UInt64 :=
  match ci with
  | .thmInfo _ => hash ci.type
  | _ => (ctorTypes env ci).foldl (fun h e => mixHash h (hash e))
      (mixHash (hash ci.type) (hash (valueOf? ci)))

def jsonEscape (s : String) : String :=
  (Json.str s).compress

#eval show CommandElabM Unit from do
  let env ← getEnv
  let decls := env.constants.map₁.toList.filterMap fun (n, ci) =>
    if inProject env n && !n.isInternal then some (n, ci) else none
  -- 1 and 2: axioms and sorries
  let mut bad : Array String := #[]
  let mut sorries : Array (Name × ConstantInfo) := #[]
  for (n, ci) in decls do
    let axs ← liftCoreM <| collectAxioms n
    for a in axs do
      unless allowedAxioms.contains a do
        bad := bad.push s!"{n} depends on axiom {a}"
    if let some v := valueOf? ci then
      if v.getUsedConstants.contains ``sorryAx then
        sorries := sorries.push (n, ci)
  -- 3: frozen interfaces
  let lines ← IO.FS.lines "scripts/interfaces.txt"
  let roots := lines.toList.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none else some l.toName
  for r in roots do
    unless env.contains r do bad := bad.push s!"interface root {r} does not exist"
  let frozen := closure env roots {}
  let lock := frozen.toList.map (fun n =>
      s!"{n} {(hashOf env (env.find? n).get!).toNat}") |>.toArray.qsort (· < ·)
  IO.FS.createDirAll ".lake/check"
  IO.FS.writeFile ".lake/check/interfaces.lock" (String.intercalate "\n" lock.toList ++ "\n")
  let sorted := sorries.qsort (·.1.toString < ·.1.toString)
  let mut entries : Array String := #[]
  let mut tasks : Array String := #[]
  for (n, ci) in sorted do
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => Name.anonymous
    let file := modName.toString.replace "." "/" ++ ".lean"
    let line := match ← liftCoreM (findDeclarationRanges? n) with
      | some r => r.range.pos.line
      | none => 0
    let doc := (← liftCoreM (findDocString? env n)).getD ""
    let h := (hash ci.type).toNat
    let kind := if ci.isTheorem then "theorem" else "definition"
    tasks := tasks.push s!"{n} {h} {kind}"
    entries := entries.push <| "{" ++ s!"\"name\": {jsonEscape n.toString}, \"file\": {jsonEscape file}, \"line\": {line}, \"hash\": \"{h}\", \"kind\": {jsonEscape kind}, \"doc\": {jsonEscape doc}" ++ "}"
  IO.FS.writeFile ".lake/check/sorries.json"
    ("[\n" ++ String.intercalate ",\n" entries.toList ++ "\n]\n")
  IO.FS.writeFile ".lake/check/tasks.lock" (String.intercalate "\n" tasks.toList ++ "\n")
  logInfo m!"{decls.length} declarations checked; {sorries.size} use sorry directly; \
    {lock.size} frozen interface entries"
  unless bad.isEmpty do
    throwError m!"check failed:\n{String.intercalate "\n" bad.toList}"

end SectionConjecture.Check
