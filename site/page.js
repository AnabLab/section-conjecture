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
    results: root.dataset.results || "",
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

  // A relative link to a file of the repository opens that file on GitHub
  // when the repository is known. Other addresses go through safeLink.
  function resolveLink(address) {
    var m = address.match(/^([\w-]+(?:\/[\w.-]+)*)(#[\w-]*)?$/);
    if (repository && m && m[1].split("/").indexOf("..") === -1) return fileLink(m[1]) + (m[2] || "");
    return safeLink(address);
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
          var about = target && target.indexOf("#target-") === 0 ? "Show this target" : "Show this declaration in the Lean statements";
          parent.appendChild(target ? el("a", { class: "lean-ref", href: target, title: about }, [code]) : code);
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
          var address = resolveLink(text.slice(close + 2, stop).trim());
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
      var stop = code[k].match(/:=|\swhere\b/);
      var cut = stop ? stop.index : -1;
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
    return statedStatus(status, header);
  }

  // The status that complete status lines state, in words.
  function statedStatus(status, header) {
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

  // The target cards on the page, so that results can link to them.
  var targetAnchors = [];

  function targetLink(name) {
    var anchor = targetAnchors.filter(function (a) { return a.written === name || (a.item && names(name, a.item)); })[0];
    return anchor ? "#" + anchor.id : leanLink(name);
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

    targetAnchors.push({ written: written, item: item, id: id });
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
    var related = resultItems.filter(function (result) {
      return result.mentions.some(function (name) { return name === written || (item && names(name, item)); });
    });
    if (related.length) {
      var line = el("p", { class: "related" }, ["Related results: "]);
      related.forEach(function (result, k) {
        if (k) line.appendChild(document.createTextNode(", "));
        var link = el("a", { href: "#" + result.id });
        inline(link, result.title, null);
        line.appendChild(link);
      });
      basis.appendChild(line);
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
    targetAnchors = [];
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

  // ------------------------------------------------------------- results

  // RESULTS.md: each "## Title" is a result. Its first paragraph may name the
  // declarations that prove it and the file that holds them:
  //
  //   Lean: `name` in [Folder/File.lean](Folder/File.lean)
  //
  // That file ends with status lines for each name, as for the targets.
  var resultItems = [];
  var LEAN_LINE = /^Lean:\s*((?:`[^`]+`\s*,\s*)*`[^`]+`)\s+in\s+\[[^\]]+\]\(([^)\s]+)\)\.?$/;

  function isLeanPath(path) {
    return /^[\w-]+(?:\/[\w.-]+)*\.lean$/.test(path) && path.split("/").indexOf("..") === -1;
  }

  // The first and last line of each "## " section of a Markdown file.
  function sectionLines(text) {
    var lines = text.split("\n");
    var out = [];
    var fence = "";
    lines.forEach(function (line, k) {
      var mark = line.match(/^\s{0,3}(`{3,}|~{3,})/);
      if (mark) {
        if (!fence) fence = mark[1].charAt(0);
        else if (mark[1].charAt(0) === fence) fence = "";
      } else if (!fence && /^\s{0,3}##\s/.test(line)) {
        if (out.length) out[out.length - 1].to = k;
        out.push({ from: k + 1, to: lines.length });
      }
    });
    out.forEach(function (range) {
      while (range.to > range.from && !lines[range.to - 1].trim()) range.to--;
    });
    return out;
  }

  // A stable id for a result, made from its title.
  function resultId(title, used) {
    var base = title.normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase()
      .replace(/[^\p{L}\p{N}]+/gu, "-").replace(/^-+|-+$/g, "") || "result";
    var id = "result-" + base;
    for (var n = 2; used[id]; n++) id = "result-" + base + "-" + n;
    used[id] = true;
    return id;
  }

  function readResults(text) {
    var intro = [];
    var items = [];
    parseBlocks(text).forEach(function (block, k) {
      if (k === 0 && block.type === "heading" && block.level === 1) return;
      if (block.type === "heading" && block.level === 2) items.push({ title: block.text, blocks: [] });
      else (items.length ? items[items.length - 1].blocks : intro).push(block);
    });
    var ranges = sectionLines(text);
    var used = {};
    items.forEach(function (result, k) {
      var first = result.blocks[0];
      var named = first && first.type === "para" ? first.text.match(LEAN_LINE) : null;
      result.names = [];
      result.path = "";
      result.badPath = "";
      if (named) {
        result.blocks = result.blocks.slice(1);
        result.names = named[1].split(",").map(function (name) { return name.trim().replace(/^`|`$/g, "").trim(); });
        if (isLeanPath(named[2])) result.path = named[2];
        else result.badPath = named[2];
      }
      result.lines = ranges[k] || null;
      result.id = resultId(result.title, used);
      result.mentions = [];
      result.blocks.forEach(function (block) {
        var texts = block.type === "list" ? block.items : [block.text || ""];
        if (block.type === "code") return;
        texts.forEach(function (t) {
          (t.match(/`[^`\n]+`/g) || []).forEach(function (code) { result.mentions.push(code.slice(1, -1).trim()); });
        });
      });
    });
    return { intro: intro, items: items };
  }

  // A link to some lines of a file: on GitHub when possible, else the file.
  function linesLink(path, from, to) {
    if (!repository) return path;
    return onGitHub("blob", path) + (/\.md$/i.test(path) ? "?plain=1" : "") + "#L" + from + (to && to !== from ? "-L" + to : "");
  }

  // The doc comment and statement of a declaration, without its proof.
  function leanStatementOnly(source, item) {
    var raw = source.split("\n");
    var code = leanCode(source).split("\n");
    var first = item.line - 1;
    while (first > 0 && raw[first - 1].trim() && (!code[first - 1].trim() || /^\s*@\[/.test(code[first - 1]))) first--;
    return raw.slice(first, item.line - 1).concat(leanHeader(source, item).split("\n")).join("\n");
  }

  var STATUS_ORDER = ["unknown", "open", "assumed", "none", "proved"];

  function resultStatus(path, source, item, name, badPath) {
    if (badPath) {
      return { kind: "unknown", label: "Status not available", summary: "\u201c" + badPath + "\u201d is not the path of a Lean file in this repository." };
    }
    if (!source || source.text === null) {
      return { kind: "unknown", label: "Status not available", summary: "The file " + path + " could not be read." };
    }
    if (!item) {
      return { kind: "unknown", label: "Not found", summary: name + " is not declared in " + path + "." };
    }
    var header = leanHeader(source.text, item);
    var status = readStatus(source.text, item.full);
    if (!status || !status.axioms) {
      return {
        kind: "unknown",
        label: "Status not stated",
        summary: path + (status
          ? " has status lines for " + name + ", but not in a form this page understands."
          : " has no status lines for " + name + ", so this page cannot say whether its proof is complete."),
        header: header,
        quote: status ? status.quote : ""
      };
    }
    return statedStatus(status, header);
  }

  function pageAddress() { return location.href.split("#")[0]; }

  function leanFolder() {
    var parts = cfg.leanStatement.split("/");
    return parts.length > 1 ? parts.slice(0, -1).join("/") + "/" : "the project's Lean folder";
  }

  // A request for an agent, shown with its parts in [square brackets] marked,
  // and a button that copies it.
  function requestBox(text, done) {
    var pre = el("pre", { class: "prompt-text" });
    showRequestText(pre, text);
    var button = el("button", { type: "button", text: "Copy the request" });
    button.addEventListener("click", function () { copyText(text, button, done); });
    return el("div", { class: "request" }, [pre, el("div", { class: "actions" }, [button])]);
  }

  function linkRow(links) {
    var row = el("p", { class: "links" });
    links.forEach(function (link) { if (link) row.appendChild(el("a", { href: link[1], text: link[0] })); });
    return row;
  }

  function newIssue(title, body) {
    return repositoryUrl + "/issues/new?title=" + encodeURIComponent(title) + "&body=" + encodeURIComponent(body);
  }

  function editPanel(result, plain, address) {
    var where = cfg.results + (result.lines ? ", lines " + result.lines.from + "\u2013" + result.lines.to : "");
    var panel = el("details", { class: "action" }, [el("summary", { text: "Suggest an edit" })]);
    var about = el("p", {}, ["The words are in "]);
    about.appendChild(el("a", { href: result.lines ? linesLink(cfg.results, result.lines.from, result.lines.to) : fileLink(cfg.results), text: where }));
    if (result.path) {
      about.appendChild(document.createTextNode(" and the Lean proof is in "));
      about.appendChild(el("a", { href: fileLink(result.path), text: result.path }));
    }
    about.appendChild(document.createTextNode("."));
    panel.appendChild(about);
    if (repository) {
      panel.appendChild(linkRow([
        ["Edit " + cfg.results + " on GitHub", onGitHub("edit", cfg.results)],
        result.path ? ["Edit " + result.path + " on GitHub", onGitHub("edit", result.path)] : null,
        ["Discuss it in a new issue", newIssue("About \u201c" + plain + "\u201d", "About the result \u201c" + plain + "\u201d (" + address + "):\n\n")]
      ]));
      panel.appendChild(el("p", { class: "hint", text: "GitHub asks you to sign in. Nothing is published until you open the pull request or the issue." }));
    }
    panel.appendChild(el("p", { text: "Or give this request to your AI agent, with your change in place of the part in square brackets:" }));
    panel.appendChild(requestBox(
      "In " + (repositoryUrl || "[address of this repository]") + ", read INSTRUCTIONS.md and follow it.\n\n" +
      "I want to change the result \u201c" + plain + "\u201d (" + address + "). Its words are in " + where +
      (result.path ? ", and its Lean proof is in " + result.path : "") + ".\n\n" +
      "The change: [describe the change].\n\n" +
      "Tell me whether this changes what the Lean declaration states or only the words. Make the change on a new branch, and show me the pull request text before you open it.",
      "Copied the request to change \u201c" + plain + "\u201d."));
    return panel;
  }

  // Where a new result goes, and how to propose one. `result` is the result it
  // relates to, or null for a new result of any kind.
  function addPanel(result, plain, address) {
    var proofFile = (result && result.path) || cfg.leanProof;
    var panel = el("details", { class: "action" }, [el("summary", { text: result ? "Add a related result" : "Propose a new result" })]);
    panel.appendChild(el("p", { text:
      "Describe the new result in a new section of " + cfg.results + (result ? ", after this one" : "") +
      ". Put its Lean proof in a new file in " + leanFolder() + ", ending with status lines like those in " + proofFile +
      ". A result that is not yet proved can start as an issue." }));
    if (repository) {
      panel.appendChild(linkRow([
        ["Open an issue about it", newIssue(result ? "Related to \u201c" + plain + "\u201d" : "A new result",
          result ? "A result related to \u201c" + plain + "\u201d (" + address + "):\n\n" : "")],
        ["Add a section to " + cfg.results + " on GitHub", onGitHub("edit", cfg.results)]
      ]));
    }
    panel.appendChild(el("p", { text: "Or give this request to your AI agent, with the result in place of the part in square brackets:" }));
    panel.appendChild(requestBox(
      "In " + (repositoryUrl || "[address of this repository]") + ", read INSTRUCTIONS.md and follow it.\n\n" +
      "I want to add a result" + (result ? " related to \u201c" + plain + "\u201d (" + address + ")" : "") +
      ": [the result, or the question it answers].\n\n" +
      "If it is not proved yet, draft an issue about it. Otherwise put the Lean proof in a new file in " + leanFolder() +
      ", ending with status lines in the form used in " + proofFile + ", and describe the result in a new section of " + cfg.results +
      (result ? " after \u201c" + plain + "\u201d" : "") + ". Run lake build, and show me the pull request text before you open it.",
      result ? "Copied the request to add a result related to \u201c" + plain + "\u201d." : "Copied the request to add a result."));
    return panel;
  }

  function resultCard(result, sources) {
    var source = result.path ? sources[result.path] : null;
    var outline = source && source.text !== null ? leanOutline(source.text) : [];
    var declared = result.names.map(function (name) {
      var item = findDeclaration(outline, name);
      return { name: name, item: item, status: resultStatus(result.path, source, item, name, result.badPath) };
    });

    var title = el("h3");
    inline(title, result.title, null);
    var plain = title.textContent;
    var address = pageAddress() + "#" + result.id;
    var head = el("header", { class: "target-head" }, [title]);
    var overall = declared.map(function (d) { return d.status; }).sort(function (a, b) {
      return STATUS_ORDER.indexOf(a.kind) - STATUS_ORDER.indexOf(b.kind);
    })[0] || { kind: "none", label: "No Lean proof named", summary: "This result names no Lean declaration." };
    head.appendChild(chip(overall));

    var words = el("div", { class: "prose" });
    showBlocks(words, result.blocks, targetLink);
    var wordsLabel = el("p", { class: "side-label" }, ["In words"]);
    if (result.lines) {
      wordsLabel.appendChild(el("a", { class: "path", href: linesLink(cfg.results, result.lines.from, result.lines.to),
        text: cfg.results + ", lines " + result.lines.from + "\u2013" + result.lines.to }));
    }

    var lean = el("div", { class: "side" }, [el("p", { class: "side-label" }, ["In Lean"])]);
    if (result.badPath) {
      lean.appendChild(el("p", { class: "hint", text: "\u201c" + result.badPath + "\u201d is not the path of a Lean file in this repository." }));
    } else if (!result.path) {
      lean.appendChild(el("p", { class: "hint", text: "No Lean declaration is named for this result." }));
    } else if (!source || source.text === null) {
      lean.appendChild(el("p", { class: "hint", text: "Could not read " + result.path + "." }));
    }
    declared.forEach(function (d) {
      if (!source || source.text === null) return;
      if (!d.item) {
        lean.appendChild(el("p", { class: "hint", text: d.name + " is not declared in " + result.path + "." }));
        return;
      }
      if (lean.childNodes.length > 1) lean.appendChild(el("p", { class: "side-label" }));
      lean.lastChild.appendChild(el("a", { class: "path", href: linesLink(result.path, d.item.line), text: result.path + ", line " + d.item.line }));
      lean.appendChild(plainLean(leanStatementOnly(source.text, d.item)));
    });

    var card = el("article", { class: "target result", id: result.id }, [
      head,
      el("div", { class: "pair" }, [el("div", { class: "side" }, [wordsLabel, words]), lean])
    ]);

    // Declarations with the same status share one sentence.
    var basis = el("div", { class: "basis" });
    if (!declared.length) basis.appendChild(el("p", { text: overall.summary }));
    var groups = [];
    declared.forEach(function (d) {
      var group = groups.filter(function (g) { return g.summary === d.status.summary; })[0];
      if (!group) groups.push(group = { summary: d.status.summary, names: [], quotes: [] });
      group.names.push(d.name);
      if (d.status.quote) group.quotes.push(d.status.quote);
    });
    groups.forEach(function (group) {
      basis.appendChild(el("p", { text: (declared.length > 1 ? group.names.join(", ") + ": " : "") + group.summary }));
      if (group.quotes.length) {
        var evidence = el("details", {}, [el("summary", { text: "What this status rests on" })]);
        group.quotes.forEach(function (quote) { evidence.appendChild(plainLean(quote)); });
        evidence.appendChild(el("p", { class: "hint", text: "Whenever the project is built, Lean compares each comment with what it finds itself, and the build fails if they differ." }));
        basis.appendChild(evidence);
      }
    });
    card.appendChild(basis);

    var copy = el("button", { type: "button", text: "Copy a link to this result" });
    copy.addEventListener("click", function () { copyText(address, copy, "Copied the link to \u201c" + plain + "\u201d."); });
    card.appendChild(el("div", { class: "result-actions" }, [
      el("div", { class: "actions" }, [copy]),
      editPanel(result, plain, address),
      addPanel(result, plain, address)
    ]));

    var entry = el("a", { href: "#" + result.id });
    inline(entry, result.title, null);
    byId("result-summary").appendChild(el("li", {}, [el("span", { class: "summary-kind", text: "Result" }), entry, chip(overall)]));
    return card;
  }

  function showResults(parsed, problem, sources) {
    var section = byId("results");
    section.hidden = false;
    byId("results-link").textContent = cfg.results;
    byId("results-link").href = fileLink(cfg.results);
    var list = byId("result-list");
    clear(list);
    clear(byId("result-summary"));
    if (!parsed) {
      list.appendChild(el("p", { class: "notice", text: "The results in " + cfg.results + " could not be read" + (problem ? " (" + problem + ")" : "") + "." }));
      return;
    }
    showBlocks(byId("results-intro"), parsed.intro, targetLink);
    parsed.items.forEach(function (result) { list.appendChild(resultCard(result, sources)); });
    if (!parsed.items.length) list.appendChild(el("p", { class: "hint", text: "No results have been recorded yet." }));
    list.appendChild(el("div", { class: "result-actions standalone" }, [addPanel(null, "", pageAddress() + "#results")]));
    typeset(section);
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
      : "In " + (repositoryUrl || "[address of this repository]") + ", read AGENTS.md and follow it.\n\n" +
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
      settle(read(cfg.prompts)),
      cfg.results ? settle(read(cfg.results)) : Promise.resolve(null)
    ]).then(function (files) {
      var words = files[0];
      var lean = files[1];
      var prompts = files[3];
      var results = files[4] && files[4].text !== null ? readResults(files[4].text) : null;
      proofText = files[2].text;
      resultItems = results ? results.items : [];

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

      if (!files[4]) return;
      var paths = [];
      resultItems.forEach(function (result) { if (result.path && paths.indexOf(result.path) === -1) paths.push(result.path); });
      Promise.all(paths.map(function (path) { return settle(read(path)); })).then(function (sources) {
        var byPath = {};
        paths.forEach(function (path, k) { byPath[path] = sources[k]; });
        showResults(results, files[4].problem, byPath);
        // A link to a result that was in the address before the result existed.
        if (/^#result-/.test(location.hash) && byId(decodeURIComponent(location.hash.slice(1)))) {
          var target = location.hash;
          location.hash = "";
          location.hash = target;
        }
      });
    });
  }

  start();
})();
