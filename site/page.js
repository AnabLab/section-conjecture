/*
 * The project page.
 *
 * Verso supplies the published declaration blocks. The source files also
 * support a plain local preview and the editable statement and prompts.
 */
(function () {
  "use strict";

  var root = document.getElementById("project");
  if (!root) return;

  var cfg = {
    statement: root.dataset.statement || "STATEMENT.md",
    leanStatement: root.dataset.leanStatement || "",
    leanProof: root.dataset.leanProof || "",
    openLabel: root.dataset.openLabel || "Statement only",
    prompts: root.dataset.prompts || "PROMPTS.md",
    repository: root.dataset.repository || "",
    branch: root.dataset.branch || "main",
    workflow: root.dataset.workflow || ""
  };

  // Mathematics is typeset by KaTeX. It is fetched only when a statement
  // contains mathematics; without it the TeX source is shown instead.
  var KATEX = {
    css: "https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.css",
    cssIntegrity: "sha384-WwGtaC6ywCHxA5cstpj/3+xIZvTez8dq2IcBQaXRkenHZ7FVVq1ZROtURwfbtTlG",
    js: "https://cdn.jsdelivr.net/npm/katex@0.19.1/dist/katex.min.js",
    jsIntegrity: "sha384-a1WQdjRj162i159OYq041X6I4K8NenkrI09LlPmiHg0YOb7CR+wJOraXwK9abpnE"
  };

  var STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"];

  // ---------------------------------------------------------------- helpers

  function byId(id) { return document.getElementById(id); }

  function el(tag, attrs, children) {
    var node = document.createElement(tag);
    Object.keys(attrs || {}).forEach(function (key) {
      if (key === "text") node.textContent = attrs[key];
      else if (key === "class") node.className = attrs[key];
      else node.setAttribute(key, attrs[key]);
    });
    (children || []).forEach(function (child) {
      if (child) node.appendChild(typeof child === "string" ? document.createTextNode(child) : child);
    });
    return node;
  }

  function clear(node) { while (node.firstChild) node.removeChild(node.firstChild); }

  function announce(text) {
    var live = byId("announce");
    live.textContent = "";
    setTimeout(function () { live.textContent = text; }, 30);
  }

  // The repository on GitHub, as "owner/name", or "" when it cannot be known.
  function findRepository() {
    if (/^[\w.-]+\/[\w.-]+$/.test(cfg.repository)) return cfg.repository;
    var host = location.hostname.match(/^([\w-]+)\.github\.io$/i);
    if (!host) return "";
    var first = location.pathname.split("/")[1] || "";
    var isFile = /\.html?$/i.test(first);
    return host[1] + "/" + (first && !isFile ? first : host[1] + ".github.io");
  }

  var repository = findRepository();
  var repositoryUrl = repository ? "https://github.com/" + repository : "";

  function onGitHub(kind, path) {
    return repositoryUrl + "/" + kind + "/" + encodeURIComponent(cfg.branch) + "/" +
      path.split("/").map(encodeURIComponent).join("/");
  }

  // Where a file of the repository can be read: on GitHub when the repository
  // is known, otherwise the file itself.
  function fileLink(path) { return repository ? onGitHub("blob", path) : path; }

  function read(path) {
    if (!path) return Promise.reject(new Error("no file named"));
    return fetch(path, { cache: "no-cache" }).then(function (response) {
      if (!response.ok) throw new Error(String(response.status));
      return response.text();
    }).then(function (text) { return text.replace(/\r\n?/g, "\n"); });
  }

  // -------------------------------------------- text with simple formatting

  var BLOCK_START = /^\s{0,3}(?:#{1,4}\s|```|~~~|>|\$\$|(?:[-*+]|\d+[.)])\s+\S|(?:-{3,}|\*{3,})\s*$)/;

  // Splits text into blocks: headings, paragraphs, lists, quotations, code,
  // displayed mathematics and rules.
  function parseBlocks(text) {
    var lines = text.replace(/\r\n?/g, "\n").split("\n");
    var out = [];
    var i = 0;
    var m;
    while (i < lines.length) {
      var line = lines[i];
      if (!line.trim()) { i++; continue; }

      if ((m = line.match(/^\s{0,3}(`{3,}|~{3,})\s*([\w-]*)\s*$/))) {
        var fence = m[1];
        var body = [];
        i++;
        while (i < lines.length && lines[i].trim() !== fence) body.push(lines[i++]);
        i++;
        out.push({ type: "code", text: body.join("\n") });
        continue;
      }

      if ((m = line.match(/^\s{0,3}(#{1,4})\s+(.*?)\s*#*\s*$/))) {
        out.push({ type: "heading", level: m[1].length, text: m[2] });
        i++;
        continue;
      }

      if (/^\s{0,3}\$\$/.test(line)) {
        var tex = line.replace(/^\s*\$\$/, "");
        i++;
        if (/\$\$\s*$/.test(tex)) {
          tex = tex.replace(/\$\$\s*$/, "");
        } else {
          while (i < lines.length && !/\$\$\s*$/.test(lines[i])) tex += "\n" + lines[i++];
          if (i < lines.length) tex += "\n" + lines[i++].replace(/\$\$\s*$/, "");
        }
        out.push({ type: "math", tex: tex.trim() });
        continue;
      }

      if (/^\s{0,3}(?:-{3,}|\*{3,})\s*$/.test(line)) {
        out.push({ type: "rule" });
        i++;
        continue;
      }

      if (/^\s{0,3}>/.test(line)) {
        var quoted = [];
        while (i < lines.length && /^\s{0,3}>/.test(lines[i])) quoted.push(lines[i++].replace(/^\s*>\s?/, ""));
        out.push({ type: "quote", text: quoted.join(" ") });
        continue;
      }

      if ((m = line.match(/^\s{0,3}(?:[-*+]|(\d+)[.)])\s+\S/))) {
        var items = [];
        while (i < lines.length) {
          var item = lines[i].match(/^\s{0,3}(?:[-*+]|\d+[.)])\s+(.*)$/);
          if (item) { items.push(item[1]); i++; }
          else if (lines[i].trim() && /^\s+/.test(lines[i])) { items[items.length - 1] += " " + lines[i].trim(); i++; }
          else break;
        }
        out.push({ type: "list", ordered: Boolean(m[1]), items: items });
        continue;
      }

      var paragraph = [lines[i++].trim()];
      while (i < lines.length && lines[i].trim() && !BLOCK_START.test(lines[i])) paragraph.push(lines[i++].trim());
      out.push({ type: "para", text: paragraph.join(" ") });
    }
    return out;
  }

  // Where the mark that closes *emphasis* or **strong** is, or -1.
  function closingMark(text, from, mark) {
    var j = from;
    while ((j = text.indexOf(mark, j)) !== -1) {
      if (mark === "*" && text[j + 1] === "*") { j += 2; continue; }
      if (j > from && !/\s/.test(text[j - 1]) && text[j - 1] !== "\\") return j;
      j += mark.length;
    }
    return -1;
  }

  // Where the dollar sign that closes inline mathematics is, or -1.
  function closingDollar(text, from) {
    var j = from;
    while ((j = text.indexOf("$", j)) !== -1) {
      var escaped = text[j - 1] === "\\";
      if (j > from && !escaped && !/\s/.test(text[j - 1]) && !/\d/.test(text[j + 1] || "")) return j;
      j++;
    }
    return -1;
  }

  // A link is kept only when the browser itself reads it as an ordinary web
  // or mail address; anything else is shown as plain text.
  function safeLink(address) {
    if (!address || /[\u0000-\u0020\u007f]/.test(address)) return null;
    var probe = document.createElement("a");
    probe.href = address;
    return /^(https?|mailto):$/.test(probe.protocol) ? probe.href : null;
  }

  function mathNode(tex, display) {
    var node = el("span", { class: display ? "math display" : "math" });
    node.textContent = display ? "$$" + tex + "$$" : "$" + tex + "$";
    node.dataset.tex = tex;
    return node;
  }

  // Adds the formatted form of one run of text to `parent`.
  // `link(name)` may return the address of a Lean declaration with that name.
  function inline(parent, text, link) {
    var plain = "";
    function flush() {
      if (plain) parent.appendChild(document.createTextNode(plain));
      plain = "";
    }
    var i = 0;
    while (i < text.length) {
      var c = text[i];
      var end;

      if (c === "\\" && /[\\`*_{}\[\]()#+\-.!$>]/.test(text[i + 1] || "")) {
        plain += text[i + 1];
        i += 2;
        continue;
      }

      if (c === "`") {
        var ticks = text.slice(i).match(/^`+/)[0];
        end = text.indexOf(ticks, i + ticks.length);
        if (end !== -1) {
          flush();
          var name = text.slice(i + ticks.length, end).trim();
          var code = el("code", { text: name });
          var target = link ? link(name) : null;
          parent.appendChild(target ? el("a", { class: "lean-ref", href: target, title: "Show this declaration in the Lean statements" }, [code]) : code);
          i = end + ticks.length;
          continue;
        }
      }

      if (c === "$" && text[i + 1] !== "$" && !/\s/.test(text[i + 1] || " ")) {
        end = closingDollar(text, i + 1);
        if (end !== -1) {
          // Punctuation next to a formula stays on the same line as the formula.
          var lead = (plain.match(/[(\[\u2018\u201c]+$/) || [""])[0];
          var tail = (text.slice(end + 1).match(/^[.,;:!?)\]\u2019\u201d]+/) || [""])[0];
          plain = plain.slice(0, plain.length - lead.length);
          flush();
          var math = mathNode(text.slice(i + 1, end), false);
          parent.appendChild(lead || tail ? el("span", { class: "nowrap" }, [lead, math, tail]) : math);
          i = end + 1 + tail.length;
          continue;
        }
      }

      if (c === "*") {
        var mark = text[i + 1] === "*" ? "**" : "*";
        if (!/\s/.test(text[i + mark.length] || " ")) {
          end = closingMark(text, i + mark.length, mark);
          if (end !== -1) {
            flush();
            var emphasis = el(mark === "**" ? "strong" : "em");
            inline(emphasis, text.slice(i + mark.length, end), link);
            parent.appendChild(emphasis);
            i = end + mark.length;
            continue;
          }
        }
      }

      if (c === "[") {
        var close = text.indexOf("](", i);
        var stop = close === -1 ? -1 : text.indexOf(")", close);
        if (stop !== -1 && text.slice(i + 1, close).indexOf("[") === -1) {
          var address = safeLink(text.slice(close + 2, stop).trim());
          if (address) {
            flush();
            var anchor = el("a", { href: address, rel: "noopener" });
            inline(anchor, text.slice(i + 1, close), null);
            parent.appendChild(anchor);
            i = stop + 1;
            continue;
          }
        }
      }

      plain += c;
      i++;
    }
    flush();
  }

  // Shows blocks in `container`. Headings are shifted so that "### x" in the
  // file sits below the page's own headings.
  function showBlocks(container, blocks, link) {
    clear(container);
    blocks.forEach(function (block) {
      var node;
      if (block.type === "heading") {
        node = el("h" + Math.min(block.level + 1, 5));
        inline(node, block.text, link);
      } else if (block.type === "para") {
        node = el("p");
        inline(node, block.text, link);
      } else if (block.type === "quote") {
        node = el("blockquote");
        inline(node, block.text, link);
      } else if (block.type === "list") {
        node = el(block.ordered ? "ol" : "ul");
        block.items.forEach(function (item) {
          var li = el("li");
          inline(li, item, link);
          node.appendChild(li);
        });
      } else if (block.type === "code") {
        node = el("pre", {}, [el("code", { text: block.text })]);
      } else if (block.type === "math") {
        node = mathNode(block.tex, true);
      } else {
        node = el("hr");
      }
      container.appendChild(node);
    });
  }

  var katexLoading = null;

  function loadKatex() {
    if (!katexLoading) {
      katexLoading = new Promise(function (resolve, reject) {
        document.head.appendChild(el("link", {
          rel: "stylesheet", href: KATEX.css, integrity: KATEX.cssIntegrity, crossorigin: "anonymous"
        }));
        var script = el("script", { src: KATEX.js, integrity: KATEX.jsIntegrity, crossorigin: "anonymous" });
        script.onload = function () { if (window.katex) resolve(window.katex); else reject(new Error("KaTeX")); };
        script.onerror = function () { reject(new Error("KaTeX")); };
        document.head.appendChild(script);
      });
    }
    return katexLoading;
  }

  function typeset(container) {
    if (!container.querySelector(".math:not(.done)")) return;
    loadKatex().then(function (katex) {
      Array.prototype.forEach.call(container.querySelectorAll(".math:not(.done)"), function (node) {
        try {
          katex.render(node.dataset.tex, node, {
            displayMode: node.classList.contains("display"),
            throwOnError: false
          });
          node.classList.add("done");
        } catch (problem) { /* the TeX source stays on the page */ }
      });
    }).catch(function () { /* no KaTeX: the TeX source stays on the page */ });
  }

  // ------------------------------------------------------------ Lean source

  var KEYWORDS = {};
  ("abbrev at axiom by calc class decreasing_by def deriving do else end example extends from fun have if " +
   "import in inductive instance lemma let local match module mutual namespace noncomputable opaque open " +
   "private protected public scoped section set_option show structure termination_by then theorem universe " +
   "variable where with").split(" ").forEach(function (word) { KEYWORDS[word] = true; });

  var WORD = /[\p{L}_][\p{L}\p{N}_'.!?]*/uy;
  var COMMAND = /#[a-z_]+/y;

  // Splits Lean source into comments, strings, keywords and the rest. This is
  // only as careful as display needs; Lean itself is the judge of the code.
  function leanTokens(source) {
    var out = [];
    var plain = "";
    var i = 0;
    var n = source.length;
    function push(type, text) {
      if (plain) out.push({ type: "plain", text: plain });
      plain = "";
      out.push({ type: type, text: text });
    }
    while (i < n) {
      var start = i;
      if (source.startsWith("/-", i)) {
        var depth = 0;
        do {
          if (source.startsWith("/-", i)) { depth++; i += 2; }
          else if (source.startsWith("-/", i)) { depth--; i += 2; }
          else i++;
        } while (depth > 0 && i < n);
        var comment = source.slice(start, i);
        push(/^\/-[-!]/.test(comment) ? "doc" : "comment", comment);
        continue;
      }
      if (source.startsWith("--", i)) {
        while (i < n && source[i] !== "\n") i++;
        push("comment", source.slice(start, i));
        continue;
      }
      if (source[i] === "\"") {
        i++;
        while (i < n && source[i] !== "\"") i += source[i] === "\\" ? 2 : 1;
        i = Math.min(i + 1, n);
        push("string", source.slice(start, i));
        continue;
      }
      COMMAND.lastIndex = i;
      var command = COMMAND.exec(source);
      if (command) {
        i += command[0].length;
        push("command", command[0]);
        continue;
      }
      WORD.lastIndex = i;
      var word = WORD.exec(source);
      if (word) {
        i += word[0].length;
        if (word[0] === "sorry") push("sorry", word[0]);
        else if (KEYWORDS[word[0]] === true) push("keyword", word[0]);
        else plain += word[0];
        continue;
      }
      plain += source[i++];
    }
    if (plain) out.push({ type: "plain", text: plain });
    return out;
  }

  // Shows Lean source in a <pre>, one element per line. With `prefix`, line n
  // gets the id prefix + n so that it can be linked to.
  function showLean(pre, source, prefix) {
    clear(pre);
    var code = el("code");
    var number = 0;
    var line;
    function newLine() {
      number++;
      line = el("span", { class: "line" });
      if (prefix) line.id = prefix + number;
      code.appendChild(line);
    }
    newLine();
    leanTokens(source.replace(/\n+$/, "")).forEach(function (token) {
      token.text.split("\n").forEach(function (part, k) {
        if (k > 0) {
          line.appendChild(document.createTextNode("\n"));
          newLine();
        }
        if (!part) return;
        line.appendChild(token.type === "plain"
          ? document.createTextNode(part)
          : el("span", { class: "tok-" + token.type, text: part }));
      });
    });
    line.appendChild(document.createTextNode("\n"));
    pre.appendChild(code);
  }

  function plainLean(source) {
    var pre = el("pre", { class: "lean plain" });
    showLean(pre, source, "");
    return pre;
  }

  // Lean source with comments and strings blanked out, line structure kept.
  function leanCode(source) {
    return leanTokens(source).map(function (token) {
      var hidden = token.type === "comment" || token.type === "doc" || token.type === "string";
      return hidden ? token.text.replace(/[^\n]/g, " ") : token.text;
    }).join("");
  }

  var MODIFIERS = "(?:@\\[[^\\]]*\\]\\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec)\\s+)*";
  var DECLARATION = new RegExp("^\\s*" + MODIFIERS +
    "(def|theorem|lemma|abbrev|structure|class|inductive|instance|axiom|opaque)\\s+([^\\s:({\\[\u2983]+)");
  var SCOPE = new RegExp("^\\s*" + MODIFIERS + "(?:section|mutual)\\b");
  var BOUNDARY = new RegExp("^\\s*(?:" + MODIFIERS +
    "(?:end|namespace|section|mutual|open|universe|variable|export|attribute|set_option|macro|syntax|notation)\\b|@\\[|#)");

  // The declarations of a Lean file, in order: kind, short name, full name
  // (with namespaces) and line number.
  function leanOutline(source) {
    var items = [];
    var scope = [];
    leanCode(source).split("\n").forEach(function (text, k) {
      var m;
      if ((m = text.match(/^\s*namespace\s+(\S+)/))) scope.push(m[1]);
      else if (SCOPE.test(text)) scope.push("");
      else if (/^\s*end\b/.test(text)) scope.pop();
      else if ((m = text.match(DECLARATION))) {
        items.push({ kind: m[1], name: m[2], full: scope.filter(Boolean).concat(m[2]).join("."), line: k + 1 });
      }
    });
    return items;
  }

  // Whether `written` can be a way of writing the declaration `item`.
  function names(written, item) {
    return written === item.full || written === item.name || item.full.endsWith("." + written);
  }

  function findDeclaration(items, written) {
    return items.filter(function (item) { return item.full === written; })[0] ||
      items.filter(function (item) { return names(written, item); })[0] || null;
  }

  // The source of one declaration: its comment, its statement and its body,
  // up to the next declaration.
  function leanExcerpt(source, item) {
    var raw = source.split("\n");
    var code = leanCode(source).split("\n");
    var first = item.line - 1;
    while (first > 0 && raw[first - 1].trim() && (!code[first - 1].trim() || /^\s*@\[/.test(code[first - 1]))) first--;
    var last = item.line;
    while (last < raw.length) {
      var startsComment = raw[last].trim().indexOf("/-") === 0 && !code[last].trim();
      if (startsComment || DECLARATION.test(code[last]) || BOUNDARY.test(code[last])) break;
      last++;
    }
    while (last > item.line && !raw[last - 1].trim()) last--;
    return raw.slice(first, last).join("\n");
  }

  // ---------------------------------------------------- the status of a proof

  // Reads the status lines for the theorem `name` from the proof file:
  //
  //   /-- info: 'Name' does not depend on any axioms -/
  //   #guard_msgs in
  //   #print axioms Name
  //
  // Only this form counts, because only this form is one that Lean checks in
  // full. `#guard_msgs (whitespace := lax) in` counts too: it still compares
  // the whole message and ignores only spacing, which long names need when
  // the comment is wrapped. No other option does, since the others can leave
  // messages out. Returns null when the file has no such lines.
  function readStatus(source, name) {
    var tokens = leanTokens(source);
    var found = [];
    var offset = 0;
    tokens.forEach(function (token, i) {
      var at = offset;
      offset += token.text.length;
      if (token.type !== "doc" || token.text.indexOf("/--") !== 0) return;
      var after = "";
      for (var j = i + 1; j < tokens.length && tokens[j].type !== "doc" && tokens[j].type !== "comment"; j++) after += tokens[j].text;
      var command = after.match(/^\s*#guard_msgs(?:\s*\(\s*whitespace\s*:=\s*(?:exact|normalized|lax)\s*\))?\s+in\s+#print\s+axioms\s+(\S+)/);
      if (!command) return;
      var said = token.text.replace(/^\/--/, "").replace(/-\/$/, "").replace(/\s+/g, " ").trim();
      var message = said.match(/^info: '(.+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$/);
      found.push({
        name: message ? message[1] : command[1],
        asked: command[1],
        axioms: !message ? null : (message[2] || "").split(",").map(function (a) { return a.trim(); }).filter(Boolean),
        quote: source.slice(at, at + token.text.length + command[0].length)
      });
    });
    var short = name.split(".").pop();
    return found.filter(function (f) { return f.name === name; })[0] ||
      found.filter(function (f) { return f.asked === name || f.asked === short; })[0] || null;
  }

  // The opening lines of a declaration, up to where its body begins.
  function leanHeader(source, item) {
    var lines = source.split("\n");
    var code = leanCode(source).split("\n");
    var out = [];
    for (var k = item.line - 1; k < lines.length && out.length < 12; k++) {
      var cut = code[k].indexOf(":=");
      if (cut !== -1) {
        out.push(lines[k].slice(0, cut).replace(/\s+$/, ""));
        break;
      }
      out.push(lines[k]);
    }
    return out.join("\n").replace(/\n+$/, "");
  }

  // The theorem in the proof file whose type is exactly the target, if any.
  function proofOf(proofSource, target) {
    var code = leanCode(proofSource);
    return leanOutline(proofSource).filter(function (item) {
      if (item.kind !== "theorem" && item.kind !== "lemma") return false;
      var header = leanHeader(code, item).replace(/\s+/g, " ").trim();
      var m = header.match(/(?:theorem|lemma)\s+\S+\s*:\s*(\S+)$/);
      return Boolean(m) && names(m[1], target);
    })[0] || null;
  }

  var MARKS = { proved: "\u2713", open: "\u25cb", assumed: "!", unknown: "?", none: "" };

  // The status of one target, in words. `target` has the target's short and
  // full name; `proofSource` is the proof file's text, or null if unreadable.
  function targetStatus(target, proofSource) {
    if (proofSource === null) {
      return { kind: "unknown", label: "Status not available", summary: "The file that records proofs, " + (cfg.leanProof || "(none named)") + ", could not be read." };
    }
    var theorem = proofOf(proofSource, target);
    if (!theorem) {
      return {
        kind: "none",
        label: cfg.openLabel,
        summary: "Stated in Lean as a proposition, which claims nothing by itself. " + cfg.leanProof + " records no proof of it."
      };
    }
    var header = leanHeader(proofSource, theorem);
    var status = readStatus(proofSource, theorem.full);
    if (!status || !status.axioms) {
      return {
        kind: "unknown",
        label: "Status not stated",
        summary: cfg.leanProof + " has a theorem of this type" + (status
          ? ", but its status lines are not in a form this page understands."
          : ", but no status lines for it, so this page cannot say whether its proof is complete."),
        header: header,
        quote: status ? status.quote : ""
      };
    }
    var open = status.axioms.indexOf("sorryAx") !== -1;
    var added = status.axioms.filter(function (a) { return a !== "sorryAx" && STANDARD_AXIOMS.indexOf(a) === -1; });
    var assumes = added.length ? " It assumes, without proof: " + added.join(", ") + "." : "";
    var said;
    if (open) {
      said = { kind: "open", label: "Not yet proved", summary: "A proof is under way but incomplete: at least one step is still marked \u201csorry\u201d." + assumes };
    } else if (added.length) {
      said = { kind: "assumed", label: "Proved from added assumptions", summary: "Lean has checked the proof, but the proof takes for granted something Lean has not checked." + assumes };
    } else {
      said = {
        kind: "proved",
        label: "Proved",
        summary: "Lean has checked a complete proof of the Lean statement. " + (status.axioms.length
          ? "It uses only standard axioms of Lean's logic: " + status.axioms.join(", ") + "."
          : "It rests on no axioms.")
      };
    }
    said.header = header;
    said.quote = status.quote;
    return said;
  }

  function chip(status) {
    return el("span", { class: "chip " + status.kind }, [
      MARKS[status.kind] ? el("span", { "aria-hidden": "true", text: MARKS[status.kind] }) : null,
      status.label
    ]);
  }

  // -------------------------------------------------- the statement in words

  var statementText = null;
  var leanText = null;
  var leanItems = [];
  var proofText = null;

  function leanLink(name) {
    var item = findDeclaration(leanItems, name);
    return item ? "#lean-" + item.line : null;
  }

  // A section of the statement that is not a target. Sections after the first
  // target are folded away so that the targets stay close together.
  function showNote(section, folded) {
    var body = el("div", { class: "prose" });
    showBlocks(body, section.blocks, leanLink);
    var title = el(folded ? "summary" : "h3");
    inline(title, section.title, null);
    if (folded) return el("details", { class: "fold" }, [title, body]);
    body.insertBefore(title, body.firstChild);
    return body;
  }

  // Keep Verso's actual DOM nodes and their hover handlers across statement previews.
  var renderedDeclarations = Array.from(root.querySelectorAll("pre[data-declaration]"));

  // Give keyboard readers one stop per distinct documented constant in each declaration.
  renderedDeclarations.forEach(function (block) {
    var seen = new Set();
    block.querySelectorAll(".const.token[data-verso-hover]").forEach(function (token) {
      if (!seen.has(token.dataset.binding)) token.tabIndex = 0;
      seen.add(token.dataset.binding);
    });
    block.addEventListener("keydown", function (event) {
      if (event.key === "Escape" && event.target._tippy) event.target._tippy.hide();
    });
  });

  // One target: its words beside its Lean declaration, with its status.
  function showTarget(section, written, number) {
    var rendered = renderedDeclarations.find(function (node) {
      return !node.isConnected && (node.dataset.marker === written || node.dataset.declaration === written);
    });
    var item = findDeclaration(leanItems, rendered ? rendered.dataset.declaration : written);
    if (!item && rendered) {
      var full = rendered.dataset.declaration;
      item = { full: full, name: full.split(".").pop(), line: Number(rendered.dataset.line) };
    }
    var status = item || leanText === null
      ? targetStatus(item || { name: written.split(".").pop(), full: written }, proofText)
      : { kind: "unknown", label: "Not in the Lean statements", summary: "There is no Lean statement to compare these words with, or to prove." };
    var id = "target-" + number;

    var title = el("h3");
    inline(title, section.title, null);

    var words = el("div", { class: "prose" });
    showBlocks(words, section.blocks, leanLink);

    var lean = el("div", { class: "side" }, [el("p", { class: "side-label" }, ["In Lean"])]);
    if (leanText === null && !rendered) {
      lean.appendChild(el("p", { class: "hint", text: "Could not read " + (cfg.leanStatement || "the Lean statements") + "." }));
    } else if (!item) {
      lean.appendChild(el("p", { class: "hint", text: written + " is not declared in " + cfg.leanStatement + "." }));
    } else {
      lean.firstChild.appendChild(el("a", { class: "path", href: "#lean-" + item.line, text: cfg.leanStatement + ", line " + item.line }));
      lean.appendChild(rendered || plainLean(leanExcerpt(leanText, item)));
    }

    var card = el("article", { class: "target", id: id }, [
      el("header", { class: "target-head" }, [title, chip(status)]),
      el("div", { class: "pair" }, [
        el("div", { class: "side" }, [el("p", { class: "side-label", text: "In words" }), words]),
        lean
      ])
    ]);

    var basis = el("div", { class: "basis" }, [el("p", { text: status.summary })]);
    if (status.header || status.quote) {
      var evidence = el("details", {}, [el("summary", { text: "What this status rests on" })]);
      if (status.header) {
        evidence.appendChild(el("p", { class: "side-label", text: "The theorem" }));
        evidence.appendChild(plainLean(status.header));
      }
      if (status.quote) {
        evidence.appendChild(el("p", { class: "side-label", text: "Its stated status" }));
        evidence.appendChild(plainLean(status.quote));
        evidence.appendChild(el("p", { class: "hint", text: "Whenever the project is built, Lean compares the first of these lines with what it finds itself, and the build fails if they differ." }));
      }
      basis.appendChild(evidence);
    }
    card.appendChild(basis);

    var entry = el("a", { href: "#" + id });
    inline(entry, section.title, null);
    byId("summary").appendChild(el("li", {}, [entry, chip(status)]));
    return card;
  }

  // Shows the statement: its title, the text before the first section, then
  // each section as a target or a note.
  function showStatement(text) {
    var blocks = parseBlocks(text);
    if (blocks.length && blocks[0].type === "heading" && blocks[0].level === 1) {
      var heading = byId("title");
      clear(heading);
      inline(heading, blocks.shift().text, null);
      document.title = heading.textContent;
    }

    var intro = [];
    var sections = [];
    blocks.forEach(function (block) {
      if (block.type === "heading" && block.level === 2) sections.push({ title: block.text, blocks: [] });
      else (sections.length ? sections[sections.length - 1].blocks : intro).push(block);
    });

    showBlocks(byId("intro"), intro, leanLink);
    byId("intro").hidden = !intro.length;

    var holder = byId("targets");
    clear(holder);
    clear(byId("summary"));
    var targets = 0;
    sections.forEach(function (section) {
      var first = section.blocks[0];
      var named = first && first.type === "para" ? first.text.match(/^Lean:\s*`([^`]+)`\.?$/) : null;
      if (named) {
        targets++;
        holder.appendChild(showTarget({ title: section.title, blocks: section.blocks.slice(1) }, named[1].trim(), targets));
      } else {
        holder.appendChild(showNote(section, targets > 0));
      }
    });

    var source = byId("status-source");
    clear(source);
    source.hidden = false;
    if (!targets) {
      source.textContent = "No target is named in " + cfg.statement + ". A section whose first line is \u201cLean: `Name`\u201d is shown beside that Lean declaration, with its status.";
    } else {
      source.appendChild(document.createTextNode("Statuses are read from "));
      source.appendChild(el("a", { href: fileLink(cfg.leanProof), text: cfg.leanProof }));
      source.appendChild(document.createTextNode(", and Lean confirms them whenever the project is built."));
      if (repository && /^[\w.-]+\.ya?ml$/.test(cfg.workflow)) {
        var runs = repositoryUrl + "/actions/workflows/" + cfg.workflow;
        source.appendChild(document.createTextNode(" Latest build of " + cfg.branch + ": "));
        source.appendChild(el("a", { href: runs + "?query=branch%3A" + encodeURIComponent(cfg.branch) }, [
          el("img", { src: runs + "/badge.svg?branch=" + encodeURIComponent(cfg.branch), alt: "build result", height: "20" })
        ]));
      }
    }
    typeset(root);
  }

  // ------------------------------------------------------------ the requests

  var requests = [];
  var NEW_TEXT = "{new-statement}";

  // PROMPTS.md: each "## Title" starts a request; the paragraphs under it
  // describe it and the code block is the text to give to an agent.
  function readRequests(text) {
    var out = [];
    var current = null;
    parseBlocks(text).forEach(function (block) {
      if (block.type === "heading" && block.level === 2) {
        current = { title: block.text, about: [], text: "" };
        out.push(current);
      } else if (!current) {
        return;
      } else if (block.type === "code" && !current.text) {
        current.text = block.text;
      } else if (block.type === "para") {
        current.about.push(block.text);
      }
    });
    return out.filter(function (request) { return request.text; });
  }

  function fillIn(text) {
    return text.split("{repository}").join(repositoryUrl || "[address of this repository]");
  }

  // Shows a request, marking the parts in [square brackets] to be filled in.
  function showRequestText(pre, text) {
    clear(pre);
    text.split(/(\[[^\]\n]+\])/).forEach(function (part, k) {
      if (!part) return;
      pre.appendChild(k % 2 ? el("span", { class: "fill", text: part }) : document.createTextNode(part));
    });
  }

  function copyText(text, button, done) {
    function finished(ok) {
      var before = button.textContent;
      button.textContent = ok ? "Copied" : "Copy failed";
      announce(ok ? done : "Copying did not work. Select the text and copy it by hand.");
      setTimeout(function () { button.textContent = before; }, 2000);
    }
    function byHand() {
      var area = el("textarea", { class: "visually-hidden", "aria-hidden": "true" });
      area.value = text;
      document.body.appendChild(area);
      area.select();
      var ok = false;
      try { ok = document.execCommand("copy"); } catch (problem) { ok = false; }
      document.body.removeChild(area);
      finished(ok);
    }
    if (navigator.clipboard && navigator.clipboard.writeText) {
      navigator.clipboard.writeText(text).then(function () { finished(true); }, byHand);
    } else {
      byHand();
    }
  }

  function showRequests(text, problem) {
    var list = byId("prompt-list");
    clear(list);
    if (text === null) {
      list.appendChild(el("p", { class: "notice", text: "The requests in " + cfg.prompts + " could not be read" + (problem ? " (" + problem + ")" : "") + "." }));
      return;
    }
    requests = readRequests(text);
    requests.forEach(function (request) {
      var filled = fillIn(request.text);
      var edits = filled.indexOf(NEW_TEXT) !== -1;
      var shown = filled.split(NEW_TEXT).join("[your new text]");
      var button = el("button", { type: "button", text: edits ? "Write the new text" : "Copy" });
      button.addEventListener("click", function () {
        if (edits) openEditor();
        else copyText(filled, button, "Copied the request \u201c" + request.title + "\u201d.");
      });
      var pre = el("pre", { class: "prompt-text" });
      showRequestText(pre, shown);
      var card = el("article", { class: "prompt" }, [
        el("div", { class: "prompt-head" }, [el("h3", { text: request.title }), button])
      ]);
      request.about.forEach(function (paragraph) {
        var p = el("p", { class: "prompt-about" });
        inline(p, paragraph, null);
        card.appendChild(p);
      });
      card.appendChild(el("details", {}, [el("summary", { text: "Read the request" }), pre]));
      list.appendChild(card);
    });
  }

  // ------------------------------------------------- suggesting a change

  var previewTimer = null;

  function openEditor() {
    if (statementText === null) return;
    var editor = byId("editor");
    var draft = byId("draft");
    if (editor.hidden) {
      draft.value = statementText;
      editor.hidden = false;
      byId("preview-banner").hidden = false;
      byId("edit-open").hidden = true;
      byId("edit-note").textContent = "";
    }
    editor.scrollIntoView({ block: "nearest" });
    draft.focus();
  }

  function closeEditor() {
    byId("editor").hidden = true;
    byId("preview-banner").hidden = true;
    byId("edit-open").hidden = false;
    showStatement(statementText);
    byId("edit-open").focus();
  }

  function copyEditRequest() {
    var draft = byId("draft").value.replace(/\r\n?/g, "\n").replace(/\s+$/, "") + "\n";
    var note = byId("edit-note");
    if (draft === statementText.replace(/\s+$/, "") + "\n") {
      note.textContent = "You have not changed the text yet.";
      return;
    }
    var template = requests.filter(function (request) { return request.text.indexOf(NEW_TEXT) !== -1; })[0];
    var text = template
      ? fillIn(template.text).split(NEW_TEXT).join(draft.replace(/\n$/, ""))
      : "In " + (repositoryUrl || "[address of this repository]") + ", read INSTRUCTIONS.md and follow it.\n\n" +
        "I want " + cfg.statement + " to read exactly as written below. Tell me whether this changes the meaning of any target, then propose the change as a pull request.\n\n" +
        "----------\n" + draft + "----------";
    copyText(text, byId("edit-copy"), "Copied the request with your version of the statement.");
    note.textContent = "Paste the request to your AI agent. It will tell you whether the meaning changes and propose the change as a pull request.";
  }

  function wireEditor() {
    byId("edit-open").addEventListener("click", openEditor);
    byId("edit-close").addEventListener("click", closeEditor);
    byId("edit-copy").addEventListener("click", copyEditRequest);
    byId("draft").addEventListener("input", function () {
      clearTimeout(previewTimer);
      previewTimer = setTimeout(function () { showStatement(byId("draft").value); }, 250);
    });
  }

  // ------------------------------------------------------------- the page

  function showLinks() {
    byId("words-link").textContent = cfg.statement;
    byId("words-link").href = fileLink(cfg.statement);
    byId("lean-link").textContent = cfg.leanStatement;
    byId("lean-link").href = fileLink(cfg.leanStatement);
    if (!repository) return;

    var line = byId("repository-line");
    line.appendChild(el("a", { href: repositoryUrl, text: repository }));
    line.appendChild(document.createTextNode(" on GitHub"));

    var join = byId("join");
    var how = byId("join-how");
    join.insertBefore(el("a", { href: repositoryUrl + "/issues", text: "Issues and research discussions" }), how);
    join.insertBefore(el("a", { href: repositoryUrl + "/issues/new", text: "Open an issue" }), how);
    join.insertBefore(el("a", { href: repositoryUrl + "/pulls", text: "Pull requests" }), how);
    how.href = onGitHub("blob", how.getAttribute("href"));

    var edit = byId("edit-github");
    edit.href = onGitHub("edit", cfg.statement);
    edit.hidden = false;

    Array.prototype.forEach.call(byId("footer-links").querySelectorAll("a"), function (a) {
      a.href = onGitHub("blob", a.getAttribute("href"));
    });
  }

  function settle(promise) {
    return promise.then(
      function (text) { return { text: text, problem: "" }; },
      function (problem) { return { text: null, problem: problem && problem.message ? problem.message : "" }; }
    );
  }

  // A link to a line of the Lean statements opens the folded file first.
  function openLeanFor(address) {
    if (/^#lean-\d+$/.test(address)) byId("lean-full").open = true;
  }

  function start() {
    showLinks();
    wireEditor();
    document.addEventListener("click", function (event) {
      var link = event.target.closest ? event.target.closest("a[href^='#lean-']") : null;
      if (link) openLeanFor(link.getAttribute("href"));
    });

    if (location.protocol === "file:") {
      var notice = byId("load-problem");
      notice.hidden = false;
      notice.textContent = "This page was opened straight from the disk, and browsers do not let it read the project's files that way. In the project's folder, run \u201cpython3 -m http.server\u201d and open the address it prints.";
      byId("edit-open").hidden = true;
      return;
    }

    Promise.all([
      settle(read(cfg.statement)),
      settle(read(cfg.leanStatement)),
      settle(read(cfg.leanProof)),
      settle(read(cfg.prompts))
    ]).then(function (files) {
      var words = files[0];
      var lean = files[1];
      var prompts = files[3];
      proofText = files[2].text;

      if (lean.text === null) {
        byId("lean").textContent = "Could not read " + (cfg.leanStatement || "the Lean statements") + (lean.problem ? " (" + lean.problem + ")" : "") + ".";
      } else {
        leanText = lean.text;
        leanItems = leanOutline(leanText);
        showLean(byId("lean"), leanText, "lean-");
      }

      if (words.text === null) {
        var problem = byId("load-problem");
        problem.hidden = false;
        problem.textContent = "Could not read " + cfg.statement + (words.problem ? " (" + words.problem + ")" : "") + ".";
        byId("edit-open").hidden = true;
      } else {
        statementText = words.text;
        showStatement(statementText);
      }

      showRequests(prompts.text, prompts.problem);

      // A link to a Lean line that was in the address before the lines existed.
      if (/^#lean-\d+$/.test(location.hash)) {
        var hash = location.hash;
        openLeanFor(hash);
        location.hash = "";
        location.hash = hash;
      }
    });
  }

  start();
})();
