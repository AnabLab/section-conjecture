import Lean

/- Advisory sample on protected main. Imports use the ordinary implementation.
   Parse with the current command state, and stop at the first unsupported form.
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

-- Match the plain forms, including the dedicated parsers in Mathlib.
private def attrName (attr : Syntax) : Name :=
  if attr.isOfKind ``Parser.Attr.simple then attr[0].getId
  else if attr.isOfKind `attrContinuity then `continuity
  else match attr.getKind with
    | .str _ s => Name.mkSimple s
    | _ => Name.anonymous

private def attrOK (attr : Syntax) : Bool :=
  if attr.isOfKind `Mathlib.Tactic.Reassoc.reassoc then
    attr.getNumArgs == 3 && attr[1].getNumArgs == 0 && attr[2].getNumArgs == 1 &&
      attr[2][0].getNumArgs == 0
  else
    [`simp, `instance, `ext, `irreducible, `implicit_reducible,
     `instance_reducible, `expose, `fun_prop, `continuity].contains (attrName attr) &&
      (attr.getArgs.extract 1 attr.getNumArgs).all fun arg =>
        arg.isOfKind nullKind && arg.getNumArgs == 0

private def notationCmd (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.«notation» || stx.isOfKind ``Parser.Command.«mixfix»

private partial def inspect (stx : Syntax) (inNotation : Bool) : Option (Syntax × String) := do
  let kind := stx.getKind
  if [``Parser.Command.«set_option», ``Parser.Term.«set_option»,
      ``Parser.Tactic.«set_option»].contains kind && !optionOK stx then
    return (stx[1], s!"option {stx[1].getId}")
  if kind == ``Parser.Term.attrInstance && !attrOK stx[1] then
    return (stx[1], s!"attribute {attrName stx[1]}")
  if kind == ``Parser.Command.eraseAttr then return (stx, s!"remove attribute {stx[1].getId}")
  if notationCmd stx && !inNotation then return (stx, s!"nested notation {kind}")
  if inNotation then
    if let some token := stx.isStrLit? then
      if ["--", "/-", "-/", "\"", "`"].any (fun s => token.contains s) then
        return (stx, "notation token")
  for arg in stx.getArgs do
    if let some reason := inspect arg inNotation then return reason
  none

private partial def unknown? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``Parser.Command.«in» then unknown? stx[0] <|> unknown? stx[2]
  else if notationCmd stx || [
    `lemma, `Lean.Parser.Command.declaration, `Lean.Parser.Command.moduleDoc, `Lean.Parser.Command.section,
    `Lean.Parser.Command.namespace, `Lean.Parser.Command.end, `Lean.Parser.Command.open,
    `Lean.Parser.Command.variable, `Lean.Parser.Command.universe, `Lean.Parser.Command.include,
    `Lean.Parser.Command.omit, `Lean.Parser.Command.attribute, `Lean.Parser.Command.set_option,
    `Lean.Parser.Command.export, `Lean.Parser.Command.eoi].contains stx.getKind then none
  else some stx

private def diagnostic (code : UInt32) (msgs : MessageLog) : IO UInt32 := do
  for msg in msgs.toList do
    if msg.severity == .error then
      IO.eprintln (← msg.toString)
      break
  return code

-- Like Frontend.processCommand, with an observation between parsing and elaboration.
private partial def observe (flag : IO.Ref Bool) : FrontendM UInt32 := do
  updateCmdPos
  let state ← getCommandState
  let input ← getInputContext
  let scope := state.scopes.head!
  let ctx := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
               openDecls := scope.openDecls : Parser.ParserModuleContext }
  let (cmd, ps, msgs) := Parser.parseCommand input ctx (← getParserState) state.messages
  if msgs.hasErrors then return ← diagnostic 11 msgs
  let finding := match unknown? cmd with
    | some sub => some (sub, s!"command {sub.getKind}")
    | none => inspect cmd (notationCmd cmd)
  if let some (whereAt, reason) := finding then
    let pos := input.fileMap.toPosition (whereAt.getPos?.getD ps.pos)
    IO.println s!"ObserveCompilation review {reason} at line {pos.line}"
    return 10
  setParserState ps
  setMessages msgs
  flag.set (notationCmd cmd)
  elabCommandAtFrontend cmd
  flag.set false
  let messages := (← getCommandState).messages
  if messages.hasErrors then return ← diagnostic 12 messages
  if Parser.isTerminalCommand cmd then return 0
  observe flag

unsafe def run (file : String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let input := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, ps, msgs) ← Parser.parseHeader input
  let opts := ({} : Options).setBool `autoImplicit false |>.setBool `relaxedAutoImplicit false
    |>.setBool `Elab.async false
  if msgs.hasErrors then return ← diagnostic 11 msgs
  enableInitializersExecution
  let name := ((file.dropEnd 5).toString.replace "/" ".").toName
  let (env, msgs) ← processHeader header opts msgs input (mainModule := name)
  if msgs.hasErrors then return ← diagnostic 13 msgs
  let flag ← IO.mkRef false
  install flag
  let state := {commandState := Command.mkState env msgs opts, parserState := ps, cmdPos := ps.pos
                : Frontend.State}
  let (code, _) ← ((observe flag).run {inputCtx := input}).run state
  if code == 0 then IO.println "ObserveCompilation complete"
  return code

end ObserveCompilation

unsafe def main (args : List String) : IO UInt32 := do
  let [file] := args | return 2
  ObserveCompilation.run file
