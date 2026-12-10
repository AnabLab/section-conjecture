import SubVerso.Module
import Verso.Code.Highlighted
import Verso.Code.Highlighted.WebAssets

open Lean Verso.Output Verso.Code SubVerso.Module

/-- A level-two section whose first paragraph names a Lean declaration is a target. -/
private def targetName? : MD4Lean.Block → Option String
  | .p #[.normal label, .code name] =>
    if label.trimAscii == "Lean:" then some (String.join name.toList) else none
  | .p #[.normal label, .code name, .normal "."] =>
    if label.trimAscii == "Lean:" then some (String.join name.toList) else none
  | _ => none

private def insertOnce (source marker content : String) : IO String := do
  let [before, after] := source.splitOn marker
    | throw <| IO.userError s!"expected exactly one {marker} in index.html"
  return before ++ content ++ after

/-- Pair each target with the source command and hover information produced by Lean. -/
def main (args : List String) : IO Unit := do
  let [input, words, output] := args | throw <| IO.userError "expected module JSON, statement Markdown and site directory"
  let root := System.FilePath.mk output
  let out := root / "verso"
  let mod ← IO.ofExcept <| Json.parse (← IO.FS.readFile input) >>= Module.fromJson?
  let some doc := Html.Markdown.parse (← IO.FS.readFile words) (math := true)
    | throw <| IO.userError s!"could not read Markdown from {words}"
  let context : HighlightHtmlM.Context Verso.Doc.Genre.none :=
    { linkTargets := {}, traverseContext := (), definitionIds := {}, options := {} }
  let mut state : Hover.State Html := {}
  let mut cards := Html.empty
  for (block, i) in doc.blocks.zipIdx do
    let .header 2 heading := block | continue
    let some marker := doc.blocks[i + 1]? >>= targetName? | continue
    let candidates := mod.items.flatMap fun item =>
      item.defines.filterMap fun name =>
        if toString name == marker || (toString name).endsWith ("." ++ marker)
        then some (name, item) else none
    let exact := candidates.filter (fun (name, _) => toString name == marker)
    let #[(name, item)] := (if exact.isEmpty then candidates else exact)
      | throw <| IO.userError s!"target {marker} must identify one declaration in the statements module"
    let body := (doc.blocks.extract (i + 2) doc.blocks.size).takeWhile fun
      | .header 2 _ => false
      | _ => true
    let prose := (Html.Markdown.blocks body).run' []
    let (code, next) := ((item.code.blockHtml "statements").run context).run state
    state := next
    cards := cards ++ html%{
      <article class="target">
        <header class="target-head"><h3>{Html.Markdown.texts heading}</h3></header>
        <div class="pair">
          <div class="side"><p class="side-label">"In words"</p><div class="prose">{prose}</div></div>
          <div class="side"><p class="side-label">"In Lean"</p>
            <pre class="verso-source" data-declaration={toString name} data-marker={marker} data-line={toString (item.start.map (·.line) |>.getD 1)}>{code}</pre>
          </div>
        </div>
      </article>}
  IO.FS.createDirAll out
  let shell ← IO.FS.readFile (root / "index.html")
  let shell ← insertOnce shell "<!-- verso-assets -->" (html%{
    <link rel="stylesheet" href="verso/highlight.css"/>
    <link rel="stylesheet" href="verso/tippy.css"/>
    <script defer="defer" src="verso/popper.js"></script>
    <script defer="defer" src="verso/tippy.js"></script>
    <script defer="defer" src="verso/highlight.js"></script>}).render
  IO.FS.writeFile (root / "index.html") (← insertOnce shell "<!-- verso-targets -->" cards.render)
  IO.FS.writeFile (out / "hovers.json") state.dedup.docJson.compress
  IO.FS.writeFile (out / "highlight.js")
    (highlightingJs "fetch('verso/hovers.json').then(response => response.json())")
  IO.FS.writeFile (out / "highlight.css") highlightingStyle
  IO.FS.writeFile (out / "popper.js") Highlighted.WebAssets.popper
  IO.FS.writeFile (out / "tippy.js") Highlighted.WebAssets.tippy
  IO.FS.writeFile (out / "tippy.css") Highlighted.WebAssets.tippy.border.css
