import SubVerso.Module
import VersoBlog
import Verso.Code.Highlighted.WebAssets
import Lake.Toml

open Lean Verso.Output Verso.Code SubVerso.Module

/-!
# The project site

Writes one static page for each entry of the page list (`pages.toml` by default) into a copy of
the committed repository. The pages form a site of Verso's blog genre, nested as in the list, and
Verso's site generator writes them with a theme that keeps the project's own markup:
`index.html` is the layout of every page and holds the project's settings,
`site/statement.html` and `site/prompts.html` are the bodies of the two special pages, and
`site/editor.html` holds the actions and the editor of every page. Every page is rendered here
from Markdown so that it reads without JavaScript; `site/page.js` then adds statuses, the editor,
copy buttons and the edit and add actions.

This program reads only the committed files and the declaration data extracted by the Lean job.
It runs no Lean code of the project.
-/

/-- One entry of the page list. -/
structure Page where
  title : String
  /-- The address under the site: `""` for the home page, `"results/add-two"` for a page in the
  section of `"results"`. -/
  path : String
  /-- The repository path of the Markdown file. -/
  source : String
  /-- `"page"`, `"statement"` or `"prompts"`. -/
  kind : String
  aliases : Array String
deriving Inhabited

/-- The settings that the layout records as attributes of `<main id="project">`. -/
structure Config where
  statement : String
  prompts : String
  pages : String
  repository : String
  branch : String

private def fail {α} (message : String) : IO α := throw <| IO.userError message

private def insertOnce (source marker content : String) (what : String := "index.html") :
    IO String := do
  let [before, after] := source.splitOn marker
    | fail s!"expected exactly one {marker} in {what}"
  return before ++ content ++ after

/-- The value of an attribute in the layout, such as `data-statement="STATEMENT.md"`. -/
private def attr? (html name : String) : Option String :=
  match html.splitOn s!" {name}=\"" with
  | _ :: rest :: _ => (rest.splitOn "\"").head?
  | _ => none

private def escapeAttr (s : String) : String :=
  s.foldl (init := "") fun acc c => acc ++ match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | '\'' => "&#39;"
    | c => c.toString

private def isSegment (s : String) : Bool :=
  match s.toList with
  | c :: rest => c.isAlphanum && rest.all fun c => c.isAlphanum || c == '-' || c == '_' || c == '.'
  | [] => false

private def segments (path : String) : List String :=
  (path.splitOn "/").filter (· ≠ "")

/-- The parent of a page path, or `none` for the home page. -/
private def parentPath? (path : String) : Option String :=
  if path.isEmpty then none
  else some ("/".intercalate (segments path).dropLast)

/-- The way from a page at this path back to the site root, such as `"../../"`. -/
private def rootPrefix (path : String) : String :=
  String.join ((segments path).map fun _ => "../")

/-- The address of a page, relative to the root. -/
private def pageAddress (page : Page) : String :=
  if page.path.isEmpty then "" else page.path ++ "/"

/-- A relative link from one page to another. -/
private def pageLink (here there : Page) : String :=
  let url := rootPrefix here.path ++ pageAddress there
  if url.isEmpty then "./" else url

/-! ## The page list -/

private def readPages (stage : System.FilePath) (cfg : Config) : IO (String × Array Page) := do
  let file := stage / cfg.pages
  let text ← IO.FS.readFile file
  let table ← match (← (Lake.Toml.loadToml (Parser.mkInputContext text cfg.pages)).toBaseIO) with
    | .ok t => pure t
    | .error log => fail s!"{cfg.pages}: {String.intercalate "; " (← log.toList.mapM (·.toString))}"
  let str (t : Lake.Toml.Table) (key : Name) : IO (Option String) :=
    match t.find? key with
    | some (.string _ s) => pure (some s)
    | none => pure none
    | some _ => fail s!"{cfg.pages}: `{key}` must be a string"
  let some siteTitle ← str table `title
    | fail s!"{cfg.pages}: give the site a title, such as title = \"My project\""
  let entries ← match table.find? `page with
    | some (.array _ xs) => pure xs
    | _ => fail s!"{cfg.pages}: list the pages as [[page]] entries"
  let mut pages : Array Page := #[]
  for entry in entries do
    let .table' _ t := entry | fail s!"{cfg.pages}: each [[page]] must be a table"
    let some title ← str t `title | fail s!"{cfg.pages}: a page has no title"
    let some path ← str t `path | fail s!"{cfg.pages}: the page “{title}” has no path"
    let kind := (← str t `kind).getD "page"
    let source ← match kind, (← str t `source) with
      | "statement", _ => pure cfg.statement
      | "prompts", _ => pure cfg.prompts
      | "page", some s => pure s
      | "page", none => fail s!"{cfg.pages}: the page “{title}” names no source file"
      | other, _ => fail s!"{cfg.pages}: unknown kind “{other}” for “{title}”"
    let aliases ← match t.find? `aliases with
      | none => pure #[]
      | some (.array _ xs) => xs.mapM fun
        | .string _ s => pure s
        | _ => fail s!"{cfg.pages}: the aliases of “{title}” must be strings"
      | some _ => fail s!"{cfg.pages}: the aliases of “{title}” must be a list"
    pages := pages.push { title, path, source, kind, aliases }
  -- Check the list as a whole, so that a mistake fails the build with a clear message.
  for page in pages do
    unless page.path.isEmpty || (page.path.splitOn "/").all isSegment do
      fail s!"{cfg.pages}: “{page.path}” is not a page path; use letters, digits and hyphens, with / between levels"
    if (pages.filter (·.path == page.path)).size > 1 then
      fail s!"{cfg.pages}: two pages have the path “{page.path}”"
    if let some parent := parentPath? page.path then
      unless pages.any (·.path == parent) do
        fail s!"{cfg.pages}: “{page.path}” is in the section “{parent}”, which is not a page"
    unless (page.source.splitOn "/").all isSegment && page.source.endsWith ".md" do
      fail s!"{cfg.pages}: the source of “{page.title}” must be a Markdown file in the repository"
    unless ← (stage / page.source).pathExists do
      fail s!"{cfg.pages}: {page.source} is not in the repository"
    if !page.path.isEmpty && (← (stage / page.path / "index.html").pathExists) then
      fail s!"{cfg.pages}: the path “{page.path}” would replace {page.path}/index.html"
  unless pages.any (·.path.isEmpty) do
    fail s!"{cfg.pages}: one page needs path = \"\", the home page"
  for kind in ["statement", "prompts"] do
    if (pages.filter (·.kind == kind)).size > 1 then
      fail s!"{cfg.pages}: only one page can have kind = \"{kind}\""
  return (siteTitle, pages)

/-! ## Markdown -/

/-- A repository path for a link in a file, resolved as GitHub resolves it. -/
private def resolvePath (file target : String) : Option String := do
  let start := if target.startsWith "/" then [] else (segments file).dropLast
  let mut parts := start
  for part in target.splitOn "/" do
    if part == "" || part == "." then continue
    if part == ".." then
      if parts.isEmpty then none
      parts := parts.dropLast
    else parts := parts ++ [part]
  return "/".intercalate parts

/-- Whether a link destination names a scheme, such as `https:`. -/
private def hasScheme (url : String) : Bool :=
  let before := url.toList.takeWhile fun c => c != ':' && c != '/' && c != '?' && c != '#'
  before.length < url.length && url.toList[before.length]? == some ':'

structure Links where
  /-- For a link in a page's text. -/
  href : String → String
  /-- For an image in a page's text. -/
  src : String → String
  /-- For a name in `code`: the target it names, if any. -/
  code : String → Option String

mutual
  private partial def fixText (links : Links) (inLink : Bool) : MD4Lean.Text → MD4Lean.Text
    | .em xs => .em (xs.map (fixText links inLink))
    | .strong xs => .strong (xs.map (fixText links inLink))
    | .u xs => .u (xs.map (fixText links inLink))
    | .del xs => .del (xs.map (fixText links inLink))
    | .a href title auto xs =>
      .a #[.normal (links.href (Html.Markdown.attrText href))] title auto (xs.map (fixText links true))
    | .img src title alt => .img #[.normal (links.src (Html.Markdown.attrText src))] title alt
    | .code c =>
      match (if inLink then none else links.code (String.join c.toList).trimAscii.toString) with
      | some url => .a #[.normal url] #[] false #[.code c]
      | none => .code c
    | t => t

  private partial def fixBlock (links : Links) : MD4Lean.Block → MD4Lean.Block
    | .p xs => .p (xs.map (fixText links false))
    | .ul tight mark items => .ul tight mark (items.map fun li => { li with contents := li.contents.map (fixBlock links) })
    | .ol tight start mark items => .ol tight start mark (items.map fun li => { li with contents := li.contents.map (fixBlock links) })
    | .header level xs => .header level (xs.map (fixText links false))
    | .blockquote bs => .blockquote (bs.map (fixBlock links))
    | .table head rows => .table (head.map (·.map (fixText links false))) (rows.map (·.map (·.map (fixText links false))))
    | b => b
end

/-- The names written in `code` in some blocks, outside code blocks. -/
private partial def mentions : MD4Lean.Block → Array String
  | .p xs | .header _ xs => textMentions xs
  | .ul _ _ items | .ol _ _ _ items => items.flatMap fun li => li.contents.flatMap mentions
  | .blockquote bs => bs.flatMap mentions
  | .table head rows => (head.flatMap textMentions) ++ rows.flatMap (·.flatMap textMentions)
  | _ => #[]
where
  textMentions (xs : Array MD4Lean.Text) : Array String := xs.flatMap fun
    | .code c => #[(String.join c.toList).trimAscii.toString]
    | .em ys | .strong ys | .u ys | .del ys | .a _ _ _ ys => textMentions ys
    | _ => #[]

/-- A heading id as GitHub makes it, so that links to `file.md#heading` work on both. -/
private def slug (text : String) : String :=
  String.ofList <| (text.toLower.toList.filter fun c =>
    c.isAlphanum || c == ' ' || c == '-' || c == '_' || c.toNat > 127).map fun c =>
      if c == ' ' then '-' else c

/-- Markdown blocks as HTML, with ids on headings. -/
private def prose (blocks : Array MD4Lean.Block) : Html := Id.run do
  let mut out := Html.empty
  let mut used : Array String := #[]
  for block in blocks do
    match block with
    | .header level xs =>
      let base := slug (Html.Markdown.plain xs)
      let mut id := base
      let mut n := 1
      while used.contains id do
        id := s!"{base}-{n}"
        n := n + 1
      used := used.push id
      out := out ++ .element s!"h{min level 6}" #[("id", id)] (Html.Markdown.texts xs)
    | b => out := out ++ Id.run ((Html.Markdown.block b).run' [])
  return out

/-- Splits off a leading `# Title`. -/
private def splitTitle (blocks : Array MD4Lean.Block) : Option (Array MD4Lean.Text) × Array MD4Lean.Block :=
  match (blocks[0]? : Option MD4Lean.Block) with
  | some (.header 1 xs) => (some xs, blocks.extract 1 blocks.size)
  | _ => (none, blocks)

/-! ## The statement -/

/-- A level-two section whose first paragraph names a Lean declaration is a target. -/
private def targetName? : MD4Lean.Block → Option String
  | .p #[.normal label, .code name] =>
    if label.trimAscii == "Lean:" then some (String.join name.toList) else none
  | .p #[.normal label, .code name, .normal "."] =>
    if label.trimAscii == "Lean:" then some (String.join name.toList) else none
  | _ => none

/-- The level-two sections of a statement: their heading, target name and body. -/
private def statementSections (blocks : Array MD4Lean.Block) :
    Array MD4Lean.Block × Array (Array MD4Lean.Text × Option String × Array MD4Lean.Block) := Id.run do
  let mut intro := #[]
  let mut sections : Array (Array MD4Lean.Text × Option String × Array MD4Lean.Block) := #[]
  for block in blocks do
    match block, sections.back? with
    | .header 2 xs, _ => sections := sections.push (xs, none, #[])
    | b, none => intro := intro.push b
    | b, some (xs, name, body) =>
      let name := if body.isEmpty && name.isNone then targetName? b else name
      let body := if body.isEmpty && name.isSome && (targetName? b).isSome then body else body.push b
      sections := sections.pop.push (xs, name, body)
  return (intro, sections)

/-- The target named `marker` among the declarations of the statements module. -/
private def findTarget (mod : SubVerso.Module.Module) (marker : String) : IO (Name × ModuleItem) := do
  let candidates := mod.items.flatMap fun item =>
    item.defines.filterMap fun name =>
      if toString name == marker || (toString name).endsWith ("." ++ marker)
      then some (name, item) else none
  let exact := candidates.filter (fun (name, _) => toString name == marker)
  let #[(name, item)] := (if exact.isEmpty then candidates else exact)
    | fail s!"target {marker} must identify one declaration in the statements module"
  return (name, item)

/-! ## Assembling pages -/

/-- Prefixes the relative `href` and `src` values of trusted layout HTML with the way back to the
root, so that the layout written for the root works at any depth. -/
private def rebase (root html : String) : String := Id.run do
  if root.isEmpty then return html
  let mut out := html
  for key in [" href=\"", " src=\""] do
    let parts := out.splitOn key
    let fixed := parts.tail.map fun part =>
      let relative := !(part.startsWith "#" || part.startsWith "/" || part.startsWith "\"" || hasScheme part)
      key ++ (if relative then root ++ part else part)
    out := String.join (parts.head! :: fixed)
  return out

private def setTitle (html title : String) : IO String := do
  let [before, rest] := html.splitOn "<title>" | fail "expected one <title> in index.html"
  let [_, after] := rest.splitOn "</title>" | fail "expected one </title> in index.html"
  return before ++ "<title>" ++ (Html.text title).render ++ "</title>" ++ after

/-- A page as a part of Verso's blog genre, whose content is the page's rendered body. -/
private def pagePart (title : String) (body : Html) : Verso.Doc.Part Verso.Genre.Blog.Page :=
  .mk #[.text title] title none #[.other (Verso.Genre.Blog.BlockExt.blob body) #[]] #[]

/-- The pages under `path`, as directories of a Verso site. -/
private partial def siteDirs (pages : Array Page) (part : Page → Verso.Doc.Part Verso.Genre.Blog.Page)
    (path : String) : Array Verso.Genre.Blog.Dir :=
  (pages.filter fun p => !p.path.isEmpty && parentPath? p.path == some path).map fun p =>
    .page ((segments p.path).getLast?.getD p.path) (.mkSimple p.path) (part p) (siteDirs pages part p.path)

/-- The theme puts each page's body into its frame: the layout, filled in for that page, before and
after the body. -/
private def frameTheme (frames : Std.HashMap String (String × String)) : Verso.Genre.Blog.Theme :=
  { Verso.Genre.Blog.Theme.default with
    primaryTemplate := do
      let path := "/".intercalate (← Verso.Genre.Blog.currentPath).toList
      let body : Html ← Verso.Genre.Blog.Template.param "content"
      let (before, after) := frames.getD path ("", "")
      return .raw (before ++ body.render ++ after)
    pageTemplate := Verso.Genre.Blog.Template.param "content" }

open Verso.Genre.Blog.Template in
/-- Verso's site generator, as `blogMain` runs it, without the copy of KaTeX and the document index
that it adds for its own themes. These pages load KaTeX themselves. -/
private def writeSite (theme : Verso.Genre.Blog.Theme) (site : Verso.Genre.Blog.Site)
    (out : System.FilePath) (components : Verso.Genre.Blog.Components := by exact %registered_components) :
    IO UInt32 :=
  Verso.withLogger fun logger => do
    let config : Verso.Genre.Blog.Config := { destination := out }
    let (site, xref) ← site.traverse config components |>.run logger
    let context : Verso.Genre.Blog.Generate.Context := {
      theme, site, xref, components, config, dir := out, header := "<!doctype html>", linkTargets := {},
      ctxt := { path := .root, config, components } }
    let (((), _), _) ← site.generate theme context .empty {} |>.run logger

def main (args : List String) : IO Unit := do
  let [input, output, repositoryArg] := args
    | fail "expected the module JSON, the site directory and the repository (owner/name, or empty)"
  let stage := System.FilePath.mk output
  let layout ← IO.FS.readFile (stage / "index.html")
  let cfg : Config := {
    statement := (attr? layout "data-statement").getD "STATEMENT.md"
    prompts := (attr? layout "data-prompts").getD "PROMPTS.md"
    pages := (attr? layout "data-pages").getD "pages.toml"
    repository := match attr? layout "data-repository" with
      | some r => if r.isEmpty then repositoryArg else r
      | none => repositoryArg
    branch := (attr? layout "data-branch").getD "main"
  }
  let (siteTitle, pages) ← readPages stage cfg
  let mod ← IO.ofExcept <| Json.parse (← IO.FS.readFile input) >>= Module.fromJson?

  -- Read every page's Markdown first: links and mentions need the whole site.
  let mut docs : Array (Array MD4Lean.Block) := #[]
  for page in pages do
    let mut text ← IO.FS.readFile (stage / page.source)
    if page.kind == "prompts" && !cfg.repository.isEmpty then
      text := text.replace "{repository}" s!"https://github.com/{cfg.repository}"
    let some doc := Html.Markdown.parse text (math := true)
      | fail s!"could not read Markdown from {page.source}"
    docs := docs.push doc.blocks
  let statementPage := pages.find? (·.kind == "statement")

  -- Targets, numbered in order as the page script numbers them.
  let mut targets : Array (String × Name) := #[]
  if let some page := statementPage then
    let some k := pages.findIdx? (·.path == page.path) | pure ()
    let (_, sections) := statementSections (splitTitle docs[k]!).2
    for (_, name?, _) in sections do
      if let some marker := name? then
        let (name, _) ← findTarget mod marker
        targets := targets.push (marker, name)
  let targetIndex (written : String) : Option Nat :=
    targets.findIdx? fun (marker, name) =>
      written == marker || written == toString name || (toString name).endsWith ("." ++ written)

  let linksFor (here : Page) : Links :=
    let root := rootPrefix here.path
    let onSite (path : String) := root ++ path
    let blob (kind path : String) := s!"https://github.com/{cfg.repository}/{kind}/{cfg.branch}/{path}"
    let href (url : String) : String :=
      if url.startsWith "#" || url.startsWith "//" || hasScheme url then url else
      let (path, fragment) := match url.splitOn "#" with
        | p :: rest => (p, if rest.isEmpty then "" else "#" ++ "#".intercalate rest)
        | [] => (url, "")
      match resolvePath here.source path with
      | none => url
      | some resolved =>
        match pages.find? (·.source == resolved) with
        | some there =>
          if there.path == here.path && !fragment.isEmpty then fragment
          else pageLink here there ++ fragment
        | none =>
          if cfg.repository.isEmpty then onSite resolved ++ fragment
          else if resolved.isEmpty then s!"https://github.com/{cfg.repository}"
          else blob "blob" resolved ++ fragment
    let src (url : String) : String :=
      if url.startsWith "//" || hasScheme url then url else
      match resolvePath here.source url with
      | some resolved => onSite resolved
      | none => url
    let code (written : String) : Option String := do
      let page ← statementPage
      let n ← targetIndex written
      let base := pageLink here page
      return (if page.path == here.path then "" else base) ++ s!"#target-{n + 1}"
    { href, src, code }

  -- Pages that mention each target in `code`.
  let mut related : Array (Array Page) := targets.map fun _ => #[]
  for (page, blocks) in pages.zip docs do
    if page.kind != "page" then continue
    let names := blocks.flatMap mentions
    for i in [0:targets.size] do
      let (marker, name) := targets[i]!
      if names.any (fun w => w == marker || w == toString name || (toString name).endsWith ("." ++ w)) then
        related := related.modify i (·.push page)

  let site : Json := Json.mkObj [
    ("title", siteTitle),
    ("pages", Json.arr <| pages.map fun p => Json.mkObj [
      ("title", p.title), ("path", p.path), ("source", p.source), ("kind", p.kind)]),
    ("moved", Json.mkObj <| pages.toList.flatMap fun p =>
      p.aliases.toList.filterMap fun a => if a.startsWith "#" then some (a, Json.str (pageAddress p)) else none)
  ]

  let statementFragment ← IO.FS.readFile (stage / "site" / "statement.html")
  let promptsFragment ← IO.FS.readFile (stage / "site" / "prompts.html")
  let editorFragment ← IO.FS.readFile (stage / "site" / "editor.html")
  -- Verso's generator writes the doctype.
  let layout := match layout.splitOn "<!doctype html>\n" with
    | "" :: rest => "<!doctype html>\n".intercalate rest
    | _ => layout
  let context : HighlightHtmlM.Context Verso.Doc.Genre.none :=
    { linkTargets := {}, traverseContext := (), definitionIds := {}, options := {} }
  let mut hovers : Hover.State Html := {}
  let mut bodies : Std.HashMap String (String × Html) := {}
  let mut frames : Std.HashMap String (String × String) := {}

  for (page, blocks) in pages.zip docs do
    let root := rootPrefix page.path
    let links := linksFor page
    let (heading?, body) := splitTitle (blocks.map (fixBlock links))
    let heading := heading?.map Html.Markdown.texts |>.getD (.text page.title)
    let headingText := heading?.map Html.Markdown.plain |>.getD page.title
    let sourceLink :=
      if cfg.repository.isEmpty then root ++ page.source
      else s!"https://github.com/{cfg.repository}/blob/{cfg.branch}/{page.source}"
    let children := pages.filter fun p => parentPath? p.path == some page.path && !p.path.isEmpty
    let ancestors := Id.run do
      let mut out : Array Page := #[]
      let mut path := parentPath? page.path
      while true do
        match path with
        | some "" | none => break
        | some p =>
          if let some q := pages.find? (·.path == p) then out := #[q] ++ out
          path := parentPath? p
      return out
    let breadcrumb : Html :=
      if ancestors.isEmpty then .empty else
      html%{<nav class="breadcrumb" aria-label="Section">{ancestors.map fun a =>
        html%{<a href={pageLink page a}>{a.title}</a><span aria-hidden="true">{Html.text " › "}</span>}}</nav>}
    -- Every page but the home page lists the pages in its section that its own text does not
    -- link to, so that each page can be reached; the menu lists those of the home page.
    let sectionList (text : String) : Html :=
      let links (c : Page) := ["\"", "#"].any fun after =>
        (text.splitOn s!"href=\"{escapeAttr (pageLink page c)}{after}").length > 1
      let unlinked := children.filter (!links ·)
      if unlinked.isEmpty || page.path.isEmpty then .empty else
      html%{<nav class="children" aria-label="In this section">
        <ul>{unlinked.map fun c => html%{<li><a href={pageLink page c}>{c.title}</a></li>}}</ul></nav>}
    let sourceLine : Html :=
      html%{<p class="page-source">{Html.text "Written in "}<a href={sourceLink}>{page.source}</a>{Html.text "."}</p>}
    let actions := rebase root editorFragment

    let mut content := ""
    let mut assets := ""
    if page.kind == "statement" then
      -- Find the targets before links are rewritten: a target's first line is plain `Lean: `Name``.
      let (intro, rawSections) := statementSections (splitTitle blocks).2
      let intro := intro.map (fixBlock links)
      let sections := rawSections.map fun (title, name?, part) =>
        (title.map (fixText links false), name?, part.map (fixBlock links))
      let mut cards := Html.empty
      -- The statement's own text, without the lists of related pages.
      let mut ownText := (prose intro).render
      let mut seenTarget := false
      let mut n := 0
      for (title, name?, part) in sections do
        ownText := ownText ++ (prose part).render
        match name? with
        | some marker =>
          let (name, item) ← findTarget mod marker
          let (code, next) := ((item.code.blockHtml "statements").run context).run hovers
          hovers := next
          let mentioned := related[n]!
          n := n + 1
          seenTarget := true
          let relatedHtml : Html :=
            if mentioned.isEmpty then .empty else
            html%{<div class="basis"><p class="related" data-marker={marker}>{Html.text "Related pages: "}{
              mentioned.mapIdx fun i p => html%{{if i > 0 then Html.text ", " else .empty}<a href={pageLink page p}>{p.title}</a>}}</p></div>}
          cards := cards ++ html%{
            <article class="target" id={s!"target-{n}"}>
              <header class="target-head"><h3>{Html.Markdown.texts title}</h3></header>
              <div class="pair">
                <div class="side"><p class="side-label">In words</p><div class="prose">{prose part}</div></div>
                <div class="side"><p class="side-label">In Lean</p>
                  <pre class="verso-source" data-declaration={toString name} data-marker={marker} data-line={toString (item.start.map (·.line) |>.getD 1)}>{code}</pre>
                </div>
              </div>
              {relatedHtml}
            </article>}
        | none =>
          let id := slug (Html.Markdown.plain title)
          cards := cards ++ (if seenTarget
            then html%{<details class="fold" id={id}><summary>{Html.Markdown.texts title}</summary><div class="prose">{prose part}</div></details>}
            else html%{<div class="prose" id={id}><h3>{Html.Markdown.texts title}</h3>{prose part}</div>})
      let mut fragment := rebase root statementFragment
      fragment ← insertOnce fragment "<!-- statement-title -->" heading.render "site/statement.html"
      fragment ← insertOnce fragment "<!-- page-actions -->" actions "site/statement.html"
      fragment ← insertOnce fragment "<!-- statement-intro -->" (prose intro).render "site/statement.html"
      fragment ← insertOnce fragment "<!-- statement-body -->" cards.render "site/statement.html"
      content := breadcrumb.render ++ fragment ++ (sectionList ownText).render
      assets := (html%{
        <link rel="stylesheet" href="verso/highlight.css"/>
        <link rel="stylesheet" href="verso/tippy.css"/>
        <script defer="defer" src="verso/popper.js"></script>
        <script defer="defer" src="verso/tippy.js"></script>
        <script defer="defer" src="verso/highlight.js"></script>}).render
    else if page.kind == "prompts" then
      let mut fragment := rebase root promptsFragment
      fragment ← insertOnce fragment "<!-- prompts-title -->" heading.render "site/prompts.html"
      fragment ← insertOnce fragment "<!-- page-actions -->" actions "site/prompts.html"
      fragment ← insertOnce fragment "<!-- prompts -->" (prose body).render "site/prompts.html"
      content := breadcrumb.render ++ fragment ++ (sectionList fragment).render ++ sourceLine.render
    else
      let text := prose body
      content := breadcrumb.render ++ (html%{
        <article class="page">
          <h1 id="title">{heading}</h1>
          {(.raw actions : Html)}
          <div class="prose" id="page-text">{text}</div>
          {sectionList text.render}
          {sourceLine}
        </article>}).render

    let nav : Html := html%{
      <p class="site-name"><a href={pageLink page (pages.find? (·.path.isEmpty)).get!}>{siteTitle}</a></p>
      <nav class="site-nav" aria-label="Pages"><ul>{(pages.filter fun p => !p.path.isEmpty && !p.path.contains '/').map fun p =>
        let current := p.path == page.path
        let within := page.path.startsWith (p.path ++ "/")
        let attrs := if current then #[("aria-current", "page")] else if within then #[("class", "within")] else #[]
        html%{<li><a href={pageLink page p} {...attrs}>{p.title}</a></li>}}</ul></nav>}

    let mut html := rebase root layout
    html ← setTitle html (if page.path.isEmpty || headingText == siteTitle then siteTitle else s!"{headingText} · {siteTitle}")
    html ← insertOnce html "<!-- verso-assets -->" (rebase root assets)
    html ← insertOnce html "<main id=\"project\""
      (s!"<main id=\"project\" data-root=\"{escapeAttr root}\" data-kind=\"{escapeAttr page.kind}\"" ++
       s!" data-path=\"{escapeAttr page.path}\" data-source=\"{escapeAttr page.source}\"" ++
       s!" data-title=\"{escapeAttr headingText}\" data-site=\"{escapeAttr site.compress}\"")
    html ← insertOnce html "<!-- site-nav -->" nav.render
    let [before, after] := html.splitOn "<!-- page -->" | fail "expected exactly one <!-- page --> in index.html"
    frames := frames.insert page.path (before, after)
    bodies := bodies.insert page.path (headingText, .raw content)

  -- Verso writes each page into its directory, nested as in the page list.
  let part (page : Page) : Verso.Doc.Part Verso.Genre.Blog.Page :=
    let (title, body) := bodies.getD page.path (page.title, .empty)
    pagePart title body
  let some home := pages.find? (·.path.isEmpty) | fail s!"{cfg.pages}: there is no home page"
  let written ← writeSite (frameTheme frames) (.page (.mkSimple "home") (part home) (siteDirs pages part "")) stage
  if written != 0 then fail "Verso could not write the site"

  -- Old addresses of pages lead to their new ones, with or without JavaScript.
  for page in pages do
    for alias in page.aliases do
      if alias.startsWith "#" then continue
      let path := "/".intercalate (segments alias)
      unless (path.splitOn "/").all isSegment do
        fail s!"{cfg.pages}: the alias “{alias}” of “{page.title}” is not a page path"
      if pages.any (·.path == path) || (← (stage / path / "index.html").pathExists) then
        fail s!"{cfg.pages}: the alias “{alias}” of “{page.title}” is already a page"
      let target := escapeAttr (rootPrefix path ++ pageAddress page)
      IO.FS.createDirAll (stage / path)
      IO.FS.writeFile (stage / path / "index.html") s!"<!doctype html>
<html lang=\"en\"><head><meta charset=\"utf-8\"><title>{(Html.text page.title).render}</title>
<meta http-equiv=\"refresh\" content=\"0; url={target}\"><link rel=\"canonical\" href=\"{target}\">
<script>location.replace(\"{target}\" + location.hash);</script></head>
<body><p>This page has moved to <a href=\"{target}\">{(Html.text page.title).render}</a>.</p></body></html>
"

  let out := stage / "verso"
  IO.FS.createDirAll out
  IO.FS.writeFile (out / "hovers.json") hovers.dedup.docJson.compress
  IO.FS.writeFile (out / "highlight.js")
    (highlightingJs "fetch(document.getElementById('project').dataset.root + 'verso/hovers.json').then(response => response.json())")
  IO.FS.writeFile (out / "highlight.css") highlightingStyle
  IO.FS.writeFile (out / "popper.js") Highlighted.WebAssets.popper
  IO.FS.writeFile (out / "tippy.js") Highlighted.WebAssets.tippy
  IO.FS.writeFile (out / "tippy.css") Highlighted.WebAssets.tippy.border.css
