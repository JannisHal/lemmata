#!/usr/bin/env node
// Seven changes to the pinned mystmd 1.14.0 bundle, nothing else (since 2026-11-29; 1.11.0
// before, with the first four). The content repository keeps an identical copy
// (tools/patch-myst.mjs), which its tools/check.sh and `npm run preview` apply, so that local
// renders match the cluster's; change both together. Run again on a bundle it has patched, it
// changes nothing; any other bundle fails closed.
// 1. It unconditionally checks npm for updates when creating a Session. Its bundled Got
//    12.6.1 can throw an uncaught onCancel error on a refused connection with Node >=24.20
//    (https://github.com/sindresorhus/got/issues/2469). Our render Jobs have no internet and
//    use a pinned MyST anyway. Remove ONLY this advisory check; page fetching, strict
//    diagnostics, and all verification remain unchanged.
// 2. (2026-11-29) It copies static files (logos, images, downloads) under a name with a hash
//    of their path, mtime and size. A fresh checkout gives every file a new mtime (git archive
//    uses the commit time), so each build renamed every unchanged file, and every page that
//    names one changed with it: no two releases shared a page. Hash the content instead: an
//    unchanged file keeps its name; a changed one still gets a new name, so browsers' caches
//    stay right.
// 3. (2026-11-29) It gives every node of a page a random key (nanoid), which the theme also
//    writes as element ids: every build changed every page, byte for byte. Number the nodes
//    instead, in document order, behind a short hash of the page's content: the same page
//    renders the same bytes, and keys stay unique within a page and apart from other pages'
//    (whose content a page can show, in a preview of a cross-reference).
// 4. (2026-11-29) Likewise the id of each anywidget (nanoid): a hash of what defines the widget
//    (its module, model, options and place in the source) instead.
// 5. (2026-11-29, new in 1.13) The site manifest lists every hidden page (`hiddenPages`), and
//    every page embeds the manifest three times. The archive hides a landing page per entry
//    and the author and month pages, so this grew with every entry on every page: 51 KB a
//    page at 54 entries, a quadratic total. The book theme v1 does not read it, and nothing
//    else in MyST does. Leave it out.
// 6. (2026-12-01) References: math in a BibTeX field came out as text without its super- and
//    subscripts ("within n1-ε" for $n^{1-\varepsilon}$), and with raw commands ("O(n\log n)",
//    "ω\le9/4"): citation-js knows 40 math commands (the Greek letters), and the sanitizer of
//    the rendered references keeps only b, a, u and i. Now KaTeX renders each $...$ of a .bib
//    file as it renders the page's math (MyST's macros, its default output); citation-js only
//    sees a placeholder, which the rendered reference gets back as KaTeX's HTML, the inline
//    citation as inline math, and a BibTeX export as the $...$ it was. Math that KaTeX cannot
//    render is an error of the .bib file (a strict build fails), not red text on the page. The
//    sanitizer also keeps sup and sub, for \textsuperscript and \textsubscript. (Letters as
//    LaTeX commands are a matter of the source: tools/lemmata.mjs validate asks for Unicode.)
// 7. (2026-12-18) Citations: MyST labels a citation with the authors' surnames and the year only
//    (getInlineCitation), and formats each reference on its own, so the style's year suffixes
//    never apply: works by the same authors in the same year read alike, in the text and in the
//    references (five papers as "Pokutta, 2026", on one page three of them). Now, as a .bib file
//    is loaded, the works whose labels would coincide are lettered a, b, c, ... as APA does, in
//    order of title (accents and a leading "A", "An" or "The" ignored; equal titles by key):
//    "Pokutta, 2026b" in the text, "Pokutta, S. (2026b)." in the reference, "n.d.-a" without a
//    year. One lettering for the whole file, so a work reads the same on every page; it is made
//    afresh at every build and may shift when a work is added, which is why nobody writes a
//    letter by hand. A BibTeX export keeps the plain year.
import fs from "node:fs";
import crypto from "node:crypto";
import { fileURLToPath } from "node:url";

const file = process.argv[2];
if (!file) throw new Error("usage: node patch-myst.mjs <mystmd/dist/myst.cjs>");
const source = fs.readFileSync(file, "utf8");
// A bundle this very script has patched ends with this line (the script's own hash).
const mark = `// Lemmata: patched by patch-myst.mjs ${crypto.createHash("sha256").update(fs.readFileSync(fileURLToPath(import.meta.url))).digest("hex")}\n`;
if (source.endsWith(mark)) {
  console.log("mystmd 1.14.0: already patched by this script; unchanged");
  process.exit(0);
}
// Fail closed if npm's pinned bundle changes; re-review the patch on any MyST upgrade.
const expected = "cf2f674f484ad1114cbddbe0b90b63190b1025b4bfee2a09bf83ba3aebdb6b00";
if (crypto.createHash("sha256").update(source).digest("hex") !== expected)
  throw new Error("unexpected mystmd 1.14.0 bundle; refusing to patch");
const once = (text, what) => { if (source.split(text).length !== 2) throw new Error(`expected exactly one ${what}`); };
const before = `    latestVersion("mystmd").then((latest2) => {
      this._latestVersion = latest2;
    }).catch(() => null);`;
once(before, "MyST update check");
const hashBefore = "  const hash2 = computeHash(`${file2}${mtime.toString()}${size.toString()}`);";
once(hashBefore, "static-file hash");
const keysBefore = "function keysTransform(mdast2) {\n  return map2(mdast2, addKeys);\n}";
once(keysBefore, "keysTransform");
const keysAfter = "function keysTransform(mdast2) {\n" +
  "  // Lemmata: deterministic keys -- the page's content hash, then the node's number in document order.\n" +
  "  const seed = computeHash(JSON.stringify(mdast2)).slice(0, 6);\n" +
  "  let n = 0;\n" +
  "  return map2(mdast2, (node3) => { if (node3.key) return; node3.key = `k${seed}${(n++).toString(36)}`; return node3; });\n" +
  "}";
const widgetBefore = "        class: data.options?.class,\n        id: nanoid()\n      }\n    ];";
once(widgetBefore, "anywidget id");
const widgetAfter = "        class: data.options?.class,\n" +
  "        // Lemmata: deterministic id, from what defines the widget.\n" +
  "        id: computeHash(JSON.stringify([data.arg, data.body ?? null, data.options ?? null, data.node?.position?.start ?? null])).slice(0, 21)\n" +
  "      }\n    ];";
const hiddenBefore = "    pages,\n    hiddenPages\n  };\n}\nasync function resolveTemplateFileOptions(";
once(hiddenBefore, "site manifest with hiddenPages");
const hiddenAfter = "    pages\n    // Lemmata: no hiddenPages -- every page embeds the manifest, and the book theme v1 does not read them.\n" +
  "  };\n}\nasync function resolveTemplateFileOptions(";
const sanitizerBefore = 'return (0, import_sanitize_html.default)(htmlStr, { allowedTags: ["b", "a", "u", "i"] });';
once(sanitizerBefore, "citation sanitizer");
const sanitizerAfter = 'return (0, import_sanitize_html.default)(htmlStr, { allowedTags: ["b", "a", "u", "i", "sup", "sub"] }); // Lemmata: sup, sub';
const parseBefore = "function parseBibTeX(source) {\n  return new import_core2.Cite(source).data;\n}";
once(parseBefore, "parseBibTeX");
const parseAfter = [
  "// Lemmata: math in .bib files, rendered by KaTeX as on the page; citation-js sees a placeholder of letters only.",
  "var LEMMATA_MATH = /* @__PURE__ */ new Map();",
  "function lemmataMathOut(source, onError) {",
  "  return source.replace(/(?<!\\\\)\\$((?:[^$\\\\]|\\\\[\\s\\S])+?)\\$/g, (whole, tex) => {",
  "    const id = `LEMMATAMATH${LEMMATA_MATH.size}X`;",
  "    let html10, error63;",
  "    try {",
  "      html10 = katex.renderToString(tex, { macros: { ...builtInMacros }, throwOnError: true, strict: \"ignore\" });",
  "    } catch (error62) {",
  "      onError(tex, error63 = error62.message);",
  "      html10 = katex.renderToString(tex, { macros: { ...builtInMacros }, throwOnError: false, strict: \"ignore\" });",
  "    }",
  "    LEMMATA_MATH.set(id, { tex, html: html10, error: error63 });",
  "    return `{${id}}`;",
  "  });",
  "}",
  "function lemmataMathBack(text7, as) {",
  "  return typeof text7 === \"string\" ? text7.replace(/LEMMATAMATH\\d+X/g, (id) => LEMMATA_MATH.has(id) ? as(LEMMATA_MATH.get(id)) : id) : text7;",
  "}",
  "// A reference whose math KaTeX cannot render fails its citations: an error of the citing page, which a strict build counts.",
  "function lemmataMathCheck(c) {",
  "  // Its own fields only: citation-js keeps the whole input in _graph.",
  "  const own = JSON.stringify(c, (k, v) => k.startsWith(\"_\") ? void 0 : v);",
  "  for (const [id] of own.matchAll(/LEMMATAMATH\\d+X/g)) if (LEMMATA_MATH.get(id)?.error) throw new Error(LEMMATA_MATH.get(id).error);",
  "}",
  "function lemmataMathInline(nodes) {",
  "  return nodes.flatMap((n) => n.type !== \"text\" || !/LEMMATAMATH\\d+X/.test(n.value) ? [n] : n.value.split(/(LEMMATAMATH\\d+X)/).filter(Boolean).map((part) =>",
  "    LEMMATA_MATH.has(part) ? { type: \"inlineMath\", value: LEMMATA_MATH.get(part).tex, html: LEMMATA_MATH.get(part).html } : { type: \"text\", value: part }));",
  "}",
  parseBefore,
].join("\n");
// 7. Year letters: helpers before getInlineCitation, whose year gets the work's letter.
const labelBefore = "function getInlineCitation(data, kind, opts) {\n  let authors = data.author;\n  if (!authors || authors.length === 0) {\n" +
  "    authors = data.editor;\n  }\n  const year = yearFromCitation(data);";
once(labelBefore, "inline citation label");
const labelAfter = String.raw`// Lemmata: works whose citations would read alike get year letters, 2026a, 2026b, ... (APA: in order of title).
var LEMMATA_LETTER = "lemmata-year-letter";
function lemmataYear(data) {
  const year = yearFromCitation(data), letter = data[LEMMATA_LETTER];
  if (!letter) return year;
  return year === "n.d." ? "n.d.-" + letter : String(year) + letter;
}
function lemmataLetter(i) {
  let s = "";
  for (let k = i + 1; k > 0; k = Math.floor((k - 1) / 26)) s = String.fromCharCode(97 + (k - 1) % 26) + s;
  return s;
}
function lemmataYearLetters(csl) {
  const plain = (nodes) => nodes.map((n) => n.value ?? plain(n.children ?? [])).join("");
  const title = (c) => String(c.title ?? "").normalize("NFKD").replace(/[\u0300-\u036f]/g, "").toLowerCase()
    .replace(/[^a-z0-9]+/g, " ").trim().replace(/^(?:a|an|the) /, "");
  const order = (c) => title(c) + "\u0000" + String(c.id ?? "");
  const groups = new Map();
  for (const c of csl) {
    delete c[LEMMATA_LETTER];
    const label = plain(getInlineCitation(c, InlineCite.p));
    if (!groups.has(label)) groups.set(label, []);
    groups.get(label).push(c);
  }
  for (const group of groups.values()) {
    if (group.length < 2) continue;
    group.sort((x, y) => order(x) < order(y) ? -1 : order(x) > order(y) ? 1 : 0);
    group.forEach((c, i) => { c[LEMMATA_LETTER] = lemmataLetter(i); });
  }
}
// The reference's first date, "(2026)" or "(2026, May 3)", gets the letter too.
function lemmataYearInReference(data, html10) {
  if (!data[LEMMATA_LETTER] || typeof html10 !== "string") return html10;
  const year = String(yearFromCitation(data));
  for (let at = html10.indexOf("(" + year); at >= 0; at = html10.indexOf("(" + year, at + 1)) {
    const next = html10[at + 1 + year.length];
    if (next === ")" || next === ",") return html10.slice(0, at + 1) + lemmataYear(data) + html10.slice(at + 1 + year.length);
  }
  return html10;
}
function getInlineCitation(data, kind, opts) {
  let authors = data.author;
  if (!authors || authors.length === 0) {
    authors = data.editor;
  }
  const year = lemmataYear(data); // Lemmata: year letter`;
const inlineBefore = "        inline(kind = InlineCite.p, opts) {\n          return getInlineCitation(c, kind, opts);\n        },";
once(inlineBefore, "inline citation");
const inlineAfter = "        inline(kind = InlineCite.p, opts) {\n          lemmataMathCheck(c); // Lemmata: math\n          return lemmataMathInline(getInlineCitation(c, kind, opts));\n        },";
const renderBefore = "        render(style2) {\n          return replaceUrlsWithAnchorElement(cleanRef(cite3.set(c).format(\"bibliography\", {\n" +
  "            template: parseCitationStyle(style2 ?? CitationJSStyles.apa),\n            format: \"html\",\n            lang: \"en-US\"\n          })), c.DOI);\n        },";
once(renderBefore, "rendered reference");
const renderAfter = "        render(style2) {\n          return lemmataYearInReference(c, lemmataMathBack(replaceUrlsWithAnchorElement(cleanRef(cite3.set(c).format(\"bibliography\", {\n" +
  "            template: parseCitationStyle(style2 ?? CitationJSStyles.apa),\n            format: \"html\",\n            lang: \"en-US\"\n          })), c.DOI), (m) => m.html)); // Lemmata: math, year letter\n        },";
const exportBefore = "        exportBibTeX() {\n          return cite3.set(c).format(\"bibtex\", { format: \"text\" });\n        }";
once(exportBefore, "BibTeX export");
const exportAfter = "        exportBibTeX() {\n          return lemmataMathBack(cite3.set(c).format(\"bibtex\", { format: \"text\" }), (m) => `$${m.tex}$`); // Lemmata: math\n        }";
const loadBefore = "  const csl = parseBibTeX(data);\n  const renderer = getCitationRenderers(csl);";
once(loadBefore, "loading a .bib file");
const loadAfter = "  // Lemmata: math KaTeX cannot render is an error of the .bib file.\n" +
  "  const csl = parseBibTeX(lemmataMathOut(data, (tex, message) => addWarningForFile(session, path48, " +
  "`Math in a reference does not render with KaTeX: $${tex}$ (${message})`, \"error\", { ruleId: RuleId.mathRenders })));\n" +
  "  lemmataYearLetters(csl); // Lemmata: 2026a, 2026b for citations that would read alike\n" +
  "  const renderer = getCitationRenderers(csl);";
fs.writeFileSync(file, source
  .replace(before, "    // Lemmata: no advisory npm update check in pinned, offline builds.")
  .replace(hashBefore, "  const hash2 = computeHash(import_node_fs.default.readFileSync(file2)); // Lemmata: by content")
  .replace(keysBefore, keysAfter)
  .replace(widgetBefore, widgetAfter)
  .replace(hiddenBefore, hiddenAfter)
  // Functions from here on: a string replacement reads $$ as $, and these contain $$.
  .replace(sanitizerBefore, () => sanitizerAfter)
  .replace(parseBefore, () => parseAfter)
  .replace(labelBefore, () => labelAfter)
  .replace(inlineBefore, () => inlineAfter)
  .replace(renderBefore, () => renderAfter)
  .replace(exportBefore, () => exportAfter)
  .replace(loadBefore, () => loadAfter) + mark);
console.log("mystmd 1.14.0: disabled advisory npm update check (Got/Node 24.22 crash); static files named by their content; " +
  "deterministic node keys and widget ids; no hidden pages in the site manifest; math in references by KaTeX; " +
  "year letters for citations that would read alike");
