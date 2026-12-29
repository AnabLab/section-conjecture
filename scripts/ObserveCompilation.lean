import Lean

open Lean

/- Compatibility experiment for a separate Lean invocation. Leave the compiler
available for notation declarations. Only the current file is under observation.
Imports and the allowed syntax functions still use their normal implementations. -/
initialize do
  let compile ← compileDeclsRef.get
  compileDeclsRef.set fun names opts => do
    let env ← getEnv
    let syntaxOnly := names.all fun name =>
      match env.find? name with
      | some info =>
        !info.isUnsafe && [``Macro, ``ParserDescr, ``TrailingParserDescr,
          ``PrettyPrinter.Unexpander].any info.type.isConstOf
      | none => false
    if syntaxOnly then compile names opts
  IO.eprintln "ObserveCompilation active"
