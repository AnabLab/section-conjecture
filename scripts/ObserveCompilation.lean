import Lean

/- Advisory sample on protected main. Imports use the ordinary implementation.
   By default stop at the first unsupported command. Only the manual survey
   continues through unfamiliar syntax inside proofs on already trusted revisions.
   This measures compatibility. It does not authorize a merge or isolate Lean. -/
open Lean Elab Frontend

namespace ObserveCompilation

-- Keep the compiler experiment separate so it can be replaced on a later Lean pin.
-- Elaboration is synchronous and each process observes just one file.
private def install (inNotation : IO.Ref Bool) : IO Unit := do
  let compile ← compileDeclsRef.get
  compileDeclsRef.set fun names opts => do
    unless ← inNotation.get do return
    let env ← getEnv
    let syntaxOnly := names.all fun name =>
      match env.find? name with
      | some info =>
        !info.isUnsafe && [``Macro, ``ParserDescr, ``TrailingParserDescr,
          ``PrettyPrinter.Unexpander].any info.type.isConstOf
      | none => false
    if syntaxOnly then compile names opts

private def optionOK (stx : Syntax) : Bool := Id.run do
  let name := stx[1].getId
  let val := stx[3]
  if stx[2].getNumArgs != 0 then return false
  if let some n := val.isNatLit? then
    return n > 0 && ((name == `maxRecDepth && n ≤ 4000) ||
      ([`maxHeartbeats, `synthInstance.maxHeartbeats].contains name && n ≤ 400000))
  return val.isAtom && val.getAtomVal == "false" &&
    [`autoImplicit, `relaxedAutoImplicit, `Elab.async, `genInjectivity, `genSizeOfSpec,
     `genSizeOf, `linter.unusedSectionVars, `linter.unusedVariables, `linter.defProp].contains name

-- Check the imported parser's full name and the shape of its arguments.
private def attrOK (attr : Syntax) : Bool :=
  let empty := fun (arg : Syntax) => arg.isOfKind nullKind && arg.getNumArgs == 0
  match attr.getKind with
  | `Lean.Parser.Attr.simple =>
    attr.getNumArgs == 2 && empty attr[1] &&
      [`reducible, `irreducible, `implicit_reducible, `instance_reducible,
       `expose, `fun_prop].contains attr[0].getId
  | `Lean.Parser.Attr.instance =>
    attr.getNumArgs == 2 && (empty attr[1] ||
      (attr[1].getNumArgs == 1 && attr[1][0].isNatLit?.isSome))
  | `Lean.Parser.Attr.simp | `Lean.Parser.Attr.ext =>
    attr.getNumArgs == 4 && (attr.getArgs.extract 1 4).all empty
  | `attrContinuity => attr.getNumArgs == 1
  | `Mathlib.Tactic.Reassoc.reassoc =>
    attr.getNumArgs == 3 && empty attr[1] && attr[2].isOfKind `Mathlib.Tactic.optAttrArg &&
      attr[2].getNumArgs == 1 && empty attr[2][0]
  | _ => false

-- Every node, including arguments of tactics and notation bodies, is checked.
-- Grouping by namespace only abbreviates the exact names in these lists.
private def under (ns : Name) (ks : List Name) : NameSet :=
  NameSet.ofList (ks.map (ns ++ ·))

private def coreKinds : NameSet :=
  under `Lean.Parser.Command
    [`abbrev, `attribute, `classTk, `ctor, `declId, `declModifiers, `declSig, `declValEqns,
     `declValSimple, `declaration, `definition, `docComment, `end, `eoi, `example, `export,
     `identPrec, `in, `include, `inductive, `infix, `infixl, `infixr, `instance, `mixfix,
     `moduleDoc, `namespace, `noncomputable, `notation, `omit, `open, `openHiding, `openOnly,
     `openScoped, `openSimple, `optDeclSig, `optDeriving, `postfix, `prefix, `private, `protected,
     `public, `section, `sectionHeader, `set_option, `structFields, `structInstBinder,
     `structSimpleBinder, `structure, `structureTk, `theorem, `universe, `variable,
     `whereStructInst] ∪
  under `Lean.Parser.Term
    [`anonymousCtor, `app, `arrow, `attrInstance, `attrKind, `attributes, `basicFun,
     `binderDefault, `byTactic, `byTactic', `cdot, `depArrow, `dotIdent, `ellipsis, `explicit,
     `explicitBinder, `explicitUniv, `forall, `fromTerm, `fun, `have, `haveI, `hole,
     `hygienicLParen, `implicitBinder, `inferInstanceAs, `instBinder, `let, `letConfig, `letDecl,
     `letI, `letId, `letIdDecl, `letPatDecl, `local, `match, `matchAlt, `matchAlts,
     `matchAltsWhereDecls, `matchDiscr, `namedArgument, `nofun, `open, `optEllipsis, `paren,
     `pipeProj, `proj, `prop, `scoped, `set_option, `show, `sort, `strictImplicitBinder,
     `structInst, `structInstField, `structInstFieldDef, `structInstFieldEqns, `structInstFields,
     `structInstLVal, `subst, `sufficesDecl, `syntheticHole, `tuple, `type, `typeAscription,
     `typeOf, `typeSpec] ∪
  under `Lean.Parser.Tactic
    [`Conv.convRw__, `Conv.convSeq, `Conv.convSeq1Indented, `acRfl, `allGoals, `apply, `assumption,
     `case, `case', `caseArg, `cases, `change, `classical, `clear, `configItem, `congr,
     `constructor, `contradiction, `decide, `discharger, `done, `dsimp, `elimTarget, `exact,
     `failIfSuccess, `first, `generalize, `generalizeArg, `induction, `inductionAlt,
     `inductionAltLHS, `inductionAlts, `intro, `left, `location, `locationHyp, `locationType,
     `locationWildcard, `match, `negConfigItem, `obtain, `omega, `open, `optConfig, `paren,
     `posConfigItem, `pushCast, `rcases, `rcasesPat.clear, `rcasesPat.ignore, `rcasesPat.one,
     `rcasesPat.paren, `rcasesPat.tuple, `rcasesPatLo, `rcasesPatMed, `refine, `refine', `renameI,
     `repeat', `replace, `right, `rintro, `rintroPat.one, `rwRule, `rwRuleSeq, `rwSeq, `set_option,
     `show, `simp, `simpAll, `simpArgs, `simpErase, `simpLemma, `simpPost, `simpPre, `simpStar,
     `simpa, `simpaArgsRest, `simpaUsingBang, `simpaUsingBangArgsRest, `skip, `specialize, `split,
     `subst, `symm, `tacticErw___, `tacticExact_mod_cast_, `tacticExfalso, `tacticHave__,
     `tacticInfer_instance, `tacticLet__, `tacticNofun, `tacticNorm_cast__, `tacticRepeat_,
     `tacticRfl, `tacticRwa__, `tacticSorry, `tacticSeq, `tacticSeq1Indented, `tacticSeqBracketed,
     `tacticSuffices_, `tacticTrivial, `tacticTry_, `unfold, `«tacticNext_=>_», `«tactic_<;>_»] ∪
  NameSet.ofList
    [`Array.«term__[:_]», `Lean.Elab.Tactic.Ext.ext, `Lean.Elab.Tactic.Ext.tacticExt1___,
     `Lean.Parser.Attr.ext, `Lean.Parser.Attr.instance, `Lean.Parser.Attr.simp,
     `Lean.Parser.Attr.simple, `Lean.Parser.Level.addLit, `Lean.Parser.Level.hole,
     `Lean.Parser.Level.imax, `Lean.Parser.Level.max, `Lean.Parser.Level.paren,
     `Lean.Parser.Termination.suffix, `Lean.Parser.precedence, `Lean.binderIdent,
     `Lean.bracketedExplicitBinders, `Lean.calc, `Lean.calcFirstStep, `Lean.calcStep,
     `Lean.calcSteps, `Lean.calcTactic, `Lean.cdot, `Lean.cdotTk, `Lean.explicitBinders,
     `Lean.unbracketedExplicitBinders, `Lean.«binderPred<_», `Lean.«binderPred>_»,
     `Lean.«binderPred∈_», `Lean.«binderPred∉_», `Lean.«binderPred≠_», `Lean.«binderPred≤_»,
     `Lean.«binderPred≥_», `Lean.«term∀__,_», `Lean.«term∃__,_», `choice, `coeFunNotation,
     `coeNotation, `coeSortNotation, `group, `hygieneInfo, `null, `num, `patternIgnore, `precArg,
     `precLead, `precMax, `precMin, `str, `tacticFunext___, `term!_, `termDepIfThenElse,
     `termIfThenElse, `token.disch, `token.discharger, `token.«⊢», `«tacticBy_cases_:_», `«term-_»,
     `«term[_]», `«term_%_», `«term_*_», `«term_++_», `«term_+_», `«term_-_», `«term_/_»,
     `«term_<_», `«term_<|_», `«term_=_», `«term_>_», `«term_\_», `«term_^_», `«term__[_]_?»,
     `«term__[_]», `«term_×'__1», `«term_×_», `«term_•_», `«term_⁻¹», `«term_↔_», `«term_∈_»,
     `«term_∉_», `«term_∘_», `«term_∣_», `«term_∧_», `«term_∨_», `«term_∩_», `«term_∪_»,
     `«term_≠_», `«term_≤_», `«term_≥_», `«term_⊂_», `«term_⊆_», `«term_⊕_», `«term{_:_//_}»,
     `«term{_}», `«term{}», `«term¬_», `«termΣ_,_», `«term‹_›», `«term∃_,_», `«term∅»]

private def allowed : NameSet :=
  coreKinds ∪
  under `Mathlib.Tactic
    [`Abel.abel, `ByContra.byContra!, `Choose.choose, `Choose.chooseBinder, `Conv.convLHS,
     `Conv.convRHS, `FieldSimp.fieldSimp, `GCongr.gcongr, `Group.group,
     `LinearCombination.linearCombination, `Positivity.positivity, `Push.pushStx, `Reassoc.reassoc,
     `Reassoc.«termReassoc_of%_»,
     `RingNF.ring, `RingNF.ringNF, `algebraizeTermSeq, `betaReduceStx, `cases', `convert,
     `filterUpwards, `induction', `linarith, `linarithArgsRest, `nlinarith, `normNum, `optAttrArg,
     `optBinderIdent, `setArgsRest, `setTactic, `splitIfs, `subscript, `subscriptTerm,
     `tacticAlgebraize__, `tacticHave_, `tacticLet_, `tacticSimp_rw___] ∪
  under `OAI.AlgebraicGeometry.ZilberPink.Nonstandard
    [`dslSplice, `dslValue, `stype, `«term‡_», `«term∀ᵂ_,_», `«tacticEventually_=>_»,
     `«tacticTransfer_[_]»] ∪
  under `OAI.NumberTheory.Transcendence.Schanuel.Circuit
    [`«term_⇝_», `«term_⊠_», `«term_◇_», `«term_⨟_», `«term_⨷_»] ∪
  NameSet.ofList
    [`AlgebraicGeometry.«termΓ(_,_)», `AlgebraicGeometry.«termΓ(_,_)_1»,
     `AlgebraicGeometry.«term_⁻¹ᵁ_», `Batteries.ExtendedBinder.extBinder,
     `Batteries.ExtendedBinder.extBinderCollection,
     `Batteries.ExtendedBinder.extBinderParenthesized, `Batteries.ExtendedBinder.extBinders,
     `Batteries.Tactic.byContra, `Batteries.Tactic.exacts, `Batteries.Tactic.tacticSwap,
     `BigOperators.bigOpBinder, `BigOperators.bigOpBinders, `BigOperators.bigprod,
     `BigOperators.bigsum, `CategoryTheory.Iso.«term_≪≫_», `CategoryTheory.Limits.«term_⨯_»,
     `CategoryTheory.MonoidalCategory.«term_⊗_», `CategoryTheory.«term_≅_»,
     `CategoryTheory.«term_≫_», `CategoryTheory.«term𝟙», `ContinuousLinearMap.«term_∘L_»,
     `ContinuousMonoidHom.«term_→ₜ*_», `Filter.«term∀ᶠ_In_,_», `Function.«term_↪_»,
     `IntermediateField.«term_⟮_,,⟯», `LaurentSeries.«term_⸨X⸩», `Lean.Elab.Tactic.finCases,
     `Lean.Elab.Term.CoeImpl.«term(↥)», `Lean.Elab.Term.«termSort*», `Lean.Elab.Term.«termType*»,
     `LinearMap.compNotation, `Mathlib.Linter.HaveILetI.tacticHaveI__,
     `Mathlib.Linter.HaveILetI.tacticLetI__, `Mathlib.Linter.Style.show,
     `Mathlib.Meta.FunProp.funPropTacStx, `Mathlib.Meta.SetNotationForOrder.subsetStx',
     `Mathlib.Meta.setBuilder, `Mathlib.Notation.«term∃!_,_», `Matrix.matrixNotation,
     `Matrix.termGL, `Matrix.vecNotation, `Matrix.«term_*ᵥ_», `Matrix.«term_ᵀ», `Matrix.«term_ᵥ*_»,
     `MeasureTheory.«term∀ᵐ_∂_,_», `Nat.«term⌈_⌉₊», `Nat.«term⌊_⌋₊», `NumberField.term𝓞,
     `MatrixGroups.term𝒮ℒ, `Polynomial.«term_[X]», `UpperHalfPlane.termℍ, `unitInterval.termI,
     `ValuativeRel.«term𝒪[_]», `ValuativeRel.«term𝓀[_]», `«DistribMulActionHomIdLocal≺»,
     `Real.«term√_», `Set.term_''_, `Set.«term_⁻¹'_», `Set.«term⋂_,_», `Set.«term⋃_,_»,
     `Submodule.«term_∙_», `TensorProduct.«term_⊗[_]_», `TensorProduct.«term_⊗_»,
     `TensorProduct.«term_⊗ₜ[_]_», `TensorProduct.«term⨂[_]_,_», `Topology.nhdsGE,
     `Topology.nhdsGT, `Topology.nhdsLE, `Topology.nhdsLT, `Topology.nhdsNE, `Topology.term𝓝,
     `Topology.«term𝓝[_]_», `Topology.«term𝓝ˢ[_]_», `Topology.«term𝓝ˢ», `attrContinuity, `lemma,
     `termℂ, `termℕ, `termℚ, `termℝ, `termℤ, `«termC(_,_)», `«termGal(_/_)», `«term_^[_]»,
     `«term_×ˢ_», `«term_ˣ», `«term_ᶜ», `«term_→*_», `«term_→+*_», `«term_→+_», `«term_→L[_]_»,
     `«term_→SL[_]_», `«term_→₀_», `«term_→ₐ[_]_», `«term_→ₗ[_]_», `«term_→ₛₗ[_]_», `«term_≃*_»,
     `«term_≃+*_», `«term_≃+_», `«term_≃_», `«term_≃ₐ[_]_», `«term_≃ₗ[_]_», `«term_≃ₜ_»,
     `«term_⊓_», `«term_⊔_», `«term_⟶_», `«term_⤳_», `«term_⧸_», `«term_⬝ᵥ_», `«term|___|»,
     `«termΠ₀_,_», `«term‖_‖», `«termℂ_[_]», `«termℕ+», `«termℕ∞», `«termℚ_[_]», `«termℤ_[_]»,
     `«term∏ᶠ_,_», `«term∑ᶠ_,_», `«term∫_In_.._,_», `«term⊤», `«term⊥», `«term⨅_,_», `«term⨆_,_»]

private def notationCmd (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.«notation» || stx.isOfKind ``Parser.Command.«mixfix»

-- Allow further term kinds only when introduced here by an inspected notation.
private def afterNotation (before after : Environment) (ks : NameSet) : NameSet := Id.run do
  let some old := Parser.getParserCategory? before `term | return ks
  let some new := Parser.getParserCategory? after `term | return ks
  return new.kinds.foldl (fun acc k _ => if old.kinds.contains k then acc else acc.insert k) ks

-- A review survives the rest of the survey. Always stop before an unsupported
-- command, attribute, option, deriving clause or notation registration.
private structure Findings where
  reports : Array (Syntax × String) := #[]
  stop : Bool := false

private def Findings.block (f : Findings) (stx : Syntax) (reason : String) : Findings :=
  ⟨f.reports.push (stx, reason), true⟩

private partial def inspect (ks : NameSet) (stx : Syntax) (inNotation : Bool)
    (f : Findings := {}) (configOwner : Name := .anonymous) : Findings := Id.run do
  if stx.isIdent || stx.isAtom then return f
  let kind := stx.getKind
  if [``Parser.Command.«set_option», ``Parser.Term.«set_option»,
      ``Parser.Tactic.«set_option»].contains kind && !optionOK stx then
    return f.block stx[1] s!"option {stx[1].getId}"
  if kind == ``Parser.Term.attrInstance && !attrOK stx[1] then
    let attr := stx[1]
    let name := if attr.isOfKind `Lean.Parser.Attr.simple then attr[0].getId else attr.getKind
    return f.block attr s!"attribute {name}"
  if kind == ``Parser.Command.eraseAttr then return f.block stx "remove attribute"
  if kind == `Lean.Parser.Command.derivingClass then return f.block stx "deriving"
  if kind == `Lean.Parser.Tactic.configItem then
    let item := stx[0]
    let pos := item.isOfKind `Lean.Parser.Tactic.posConfigItem
    let simple := [`Lean.Parser.Tactic.simp, `Lean.Parser.Tactic.simpAll,
      `Lean.Parser.Tactic.dsimp, `Lean.Parser.Tactic.simpaArgsRest,
      `Lean.Parser.Tactic.simpaUsingBangArgsRest].contains configOwner
    let transfer := configOwner == `OAI.AlgebraicGeometry.ZilberPink.Nonstandard.«tacticTransfer_[_]»
    unless (transfer && pos && item[1].getId == `merge) ||
        (simple && (pos || item.isOfKind `Lean.Parser.Tactic.negConfigItem) &&
          [`contextual, `zeta, `beta, `iota, `proj, `arith, `decide].contains item[1].getId) do
      return f.block stx "tactic configuration"
  if notationCmd stx then
    if !inNotation then return f.block stx s!"nested notation {kind}"
    if stx[5].getNumArgs != 0 then return f.block stx[5] "named notation"
  if inNotation then
    if stx.isAntiquot || stx.isAntiquotSplice || stx.isAntiquotSuffixSplice then
      return f.block stx "notation antiquotation"
    if let some token := stx.isStrLit? then
      if ["--", "/-", "-/", "\"", "`"].any (fun s => token.contains s) then
        return f.block stx "notation token"
  let mut result := f
  -- Projection indices are atomic tokens (Lean.fieldIdxKind), not registered parsers.
  if kind != fieldIdxKind && !ks.contains kind then
    if inNotation || (`Lean.Parser.Command).isPrefixOf kind then
      return f.block stx s!"syntax {kind}"
    result := {f with reports := f.reports.push (stx, s!"syntax {kind}")}
  -- Only carry the owning tactic through the wrappers of its own configuration.
  let owner := if kind == `Lean.Parser.Tactic.optConfig || kind == nullKind then
    configOwner else Name.anonymous
  for arg in stx.getArgs do
    let next := if arg.isOfKind `Lean.Parser.Tactic.optConfig then kind else owner
    result := inspect ks arg inNotation result next
  return result

private partial def unknown? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.«in» then unknown? stx[0] <|> unknown? stx[2]
  else if notationCmd stx || [
    `lemma, `Lean.Parser.Command.declaration, `Lean.Parser.Command.moduleDoc,
    `Lean.Parser.Command.section, `Lean.Parser.Command.namespace, `Lean.Parser.Command.end,
    `Lean.Parser.Command.open, `Lean.Parser.Command.variable, `Lean.Parser.Command.universe,
    `Lean.Parser.Command.include, `Lean.Parser.Command.omit, `Lean.Parser.Command.attribute,
    `Lean.Parser.Command.set_option, `Lean.Parser.Command.export, `Lean.Parser.Command.eoi
  ].contains stx.getKind then none
  else some stx

-- Check the header before Lean loads any imports. As in the sample, imported
-- modules themselves must come from the trusted build of the selected revision.
private def checkHeader (header : HeaderSyntax) : Option (Syntax × String) := do
  if !header.raw[1].isNone then return (header.raw[1], "prelude")
  for imp in header.raw[2].getArgs do
    if !imp[1].isNone || !imp[3].isNone then return (imp, "import modifier")
    let name := imp[4].getId
    let roots := [`Init, `Std, `Lean, `Mathlib, `Batteries, `OAI, `TauCeti, `StacksFrontier,
      `ValuedFieldTheory, `Belyi, `Oka, `TemperedFundamentalGroups, `Heights, `CebotarevDensity,
      `SectionConjecture]
    if !roots.any (·.isPrefixOf name) || !name.components.all (fun
        | .str _ s => !s.isEmpty && s.all isIdRest
        | _ => false) then return (imp, "import name")
  none

private def review (input : Parser.InputContext) (whereAt : Syntax) (reason : String) :
    IO UInt32 := do
  let pos := input.fileMap.toPosition (whereAt.getPos?.getD 0)
  IO.println s!"ObserveCompilation review {reason} at line {pos.line}"
  return 10

private def diagnostic (code : UInt32) (msgs : MessageLog) : IO UInt32 := do
  for msg in msgs.toList do
    if msg.severity == .error then
      IO.eprintln (← msg.toString)
      break
  return code

-- Like Frontend.processCommand, with an observation between parsing and elaboration.
private partial def observe (flag : IO.Ref Bool) (ks : NameSet) (inspection : Nat)
    (survey reviewed : Bool) :
    FrontendM UInt32 := do
  updateCmdPos
  let state ← getCommandState
  let input ← getInputContext
  let scope := state.scopes.head!
  let ctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls : Parser.ParserModuleContext }
  let (cmd, ps, msgs) := Parser.parseCommand input ctx (← getParserState) state.messages
  if msgs.hasErrors then return ← diagnostic 11 msgs
  let start ← IO.monoMsNow
  let finding := match unknown? cmd with
    | some sub => Findings.block {} sub s!"command {sub.getKind}"
    | none => inspect ks cmd (notationCmd cmd)
  let elapsed := inspection + ((← IO.monoMsNow) - start)
  for (whereAt, reason) in finding.reports do
    discard <| review input whereAt reason
  let reviewed := reviewed || !finding.reports.isEmpty
  if finding.stop || (reviewed && !survey) then
    IO.println s!"ObserveCompilation inspection {elapsed} ms"
    return 10
  -- In survey mode the rest of the file can depend on this tactic's result.
  for (sub, _) in finding.reports do
    if Parser.Tactic.Doc.isTactic state.env sub.getKind then
      let pos := input.fileMap.toPosition (sub.getPos?.getD 0)
      IO.println s!"ObserveCompilation after an unlisted tactic at line {pos.line}"
      break
  setParserState ps
  setMessages msgs
  flag.set (notationCmd cmd)
  elabCommandAtFrontend cmd
  flag.set false
  let result ← getCommandState
  if result.messages.hasErrors then return ← diagnostic 12 result.messages
  if Parser.isTerminalCommand cmd then
    IO.println s!"ObserveCompilation inspection {elapsed} ms"
    return if reviewed then 10 else 0
  if notationCmd cmd then
    let beginUpdate ← IO.monoMsNow
    let next := afterNotation state.env result.env ks
    observe flag next (elapsed + ((← IO.monoMsNow) - beginUpdate)) survey reviewed
  else
    observe flag ks elapsed survey reviewed

unsafe def run (file : String) (survey : Bool) : IO UInt32 := do
  let start ← IO.monoMsNow
  initSearchPath (← findSysroot)
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, msgs) ← Parser.parseHeader input
  let opts := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false
    |>.setBool `Elab.async false
  if msgs.hasErrors then return ← diagnostic 11 msgs
  if let some (stx, reason) := checkHeader header then return ← review input stx reason
  enableInitializersExecution
  let name := ((file.dropEnd 5).toString.replace "/" ".").toName
  let (env, msgs) ← processHeader header opts msgs input (mainModule := name)
  if msgs.hasErrors then return ← diagnostic 13 msgs
  let loaded ← IO.monoMsNow
  IO.println s!"ObserveCompilation imports {loaded - start} ms"
  let flag ← IO.mkRef false
  install flag
  let state := {commandState := Command.mkState env msgs opts, parserState := ps, cmdPos := ps.pos
                : Frontend.State}
  let (code, _) ← ((observe flag allowed 0 survey false).run {inputCtx := input}).run state
  IO.println s!"ObserveCompilation commands {(← IO.monoMsNow) - loaded} ms"
  if code == 0 then IO.println "ObserveCompilation complete"
  return code

end ObserveCompilation

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [file] => ObserveCompilation.run file false
  | ["--survey", file] => ObserveCompilation.run file true
  | _ => return 2
