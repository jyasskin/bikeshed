from __future__ import annotations

from collections.abc import Mapping, Sequence
import dataclasses
import re

from . import h, t
from . import messages as m
from .h.parser.html import ATTR_SHORTCUTS

# Output-only public `data-lean-*` attributes derived automatically by Bikeshed
# (never authored directly in `.bs` input).
DERIVED_DATA_LEAN_ATTRS: frozenset[str] = frozenset(
    {
        "data-lean-module",
        "data-lean-member-of",
        "data-lean-field",
    },
)

# Exact 15 public `data-lean-*` attributes reflected onto opted-in `<dfn>`s
# (and anonymous opted-in `<div algorithm>`s) in published HTML:
# 12 author-input attributes + 3 output-only derived attributes.
PUBLIC_DATA_LEAN_ATTRS: frozenset[str] = frozenset(
    {
        "data-lean-name",
        "data-lean-module",
        "data-lean-kind",
        "data-lean-params",
        "data-lean-context-params",
        "data-lean-ret",
        "data-lean-effect",
        "data-lean-type",
        "data-lean-value-type",
        "data-lean-refined-type",
        "data-lean-member-of",
        "data-lean-field",
        "data-lean-ctor",
        "data-lean-elem-fn",
        "data-lean-list-helper",
    },
)

_INPUT_PUBLIC_DATA_LEAN_ATTRS: frozenset[str] = PUBLIC_DATA_LEAN_ATTRS - DERIVED_DATA_LEAN_ATTRS
_PUBLIC_LEAN_SUFFIXES: frozenset[str] = frozenset(a.removeprefix("data-lean-") for a in PUBLIC_DATA_LEAN_ATTRS)

# All 20 valid canonical input `bs-lean` / `bs-lean-*` attributes stored in `Element.rareBs`.
VALID_BS_LEAN_ATTRS: frozenset[str] = frozenset(
    v for v in ATTR_SHORTCUTS.values() if v == "bs-lean" or v.startswith("bs-lean-")
)

VALID_LEAN_KINDS: frozenset[str] = frozenset(
    {
        "type",
        "const",
        "set",
        "set-family",
        "predicate",
        "enum",
        "sum",
        "lookup-table",
        "struct",
        "unit",
        "grammar",
        "algorithm",
        "state-machine",
        "alias",
    },
)

VALID_LEAN_EFFECTS: frozenset[str] = frozenset(
    {
        "pure",
        "option",
        "except",
        "parse",
        "state-machine",
        "mut-pos",
        "mut-self",
        "mut-queue",
    },
)

_LEAN_IDENT_SEG = r"[A-Za-z_][A-Za-z0-9_']*"
_LEAN_IDENT_RE = re.compile(rf"^{_LEAN_IDENT_SEG}(?:\.{_LEAN_IDENT_SEG})*$")
_IDENT_ATTRS = frozenset(
    {
        "bs-lean-name",
        "bs-lean-ctor",
        "bs-lean-spec-name-fn",
        "bs-lean-elem-fn",
        "bs-lean-list-helper",
        "bs-lean-refined-type",
        "bs-lean-state-type",
    },
)
_SINGLE_DFN_PROP_ATTRS: tuple[str, ...] = (
    "bs-lean-manual",
    "bs-lean-name",
    "bs-lean-kind",
    "bs-lean-effect",
    "bs-lean-params",
    "bs-lean-context-params",
    "bs-lean-ret",
    "bs-lean-type",
    "bs-lean-value-type",
    "bs-lean-refined-type",
    "bs-lean-elem-fn",
    "bs-lean-list-helper",
)
_CONTAINER_SCOPING_TAGS = frozenset({"section", "div", "table", "dl", "ul", "ol", "tr", "li", "dt", "dd"})
_HEADING_LEVELS: dict[str, int] = {"h2": 2, "h3": 3, "h4": 4, "h5": 5, "h6": 6}
_NON_NORMATIVE_TAGS = frozenset({"pre", "script", "style"})


def isValidLeanIdent(name: str) -> bool:
    return bool(_LEAN_IDENT_RE.match(name.strip()))


def deriveLeanName(text: str, kind: str | None = None) -> str:
    """Deterministically derive a spec-agnostic Lean identifier from `<dfn>` primary text."""
    parts = [p for p in re.split(r"[^A-Za-z0-9]+", text.strip()) if p]
    if not parts:
        return "unnamed"

    def pascalWord(w: str) -> str:
        return w if w[0].isupper() else w[0].upper() + w[1:]

    def lowerFirstWord(w: str) -> str:
        if w.isupper():
            return w.lower()
        return w[0].lower() + w[1:]

    if kind == "set":
        stem = "".join(pascalWord(p) for p in parts)
        if stem.startswith("Is") and len(stem) > 2 and stem[2].isupper():
            return "i" + stem[1:]
        return "is" + stem
    if kind in ("type", "struct", "enum", "sum", "set-family", "grammar"):
        return "".join(pascalWord(p) for p in parts)
    return lowerFirstWord(parts[0]) + "".join(pascalWord(p) for p in parts[1:])


def deriveSumCtorName(variantText: str, sumPrimaryText: str) -> str:
    """Derive a constructor identifier for a sum-type variant, stripping redundant trailing words shared with the sum type."""
    varParts = [p for p in re.split(r"[^A-Za-z0-9]+", variantText.strip()) if p]
    sumParts = [p for p in re.split(r"[^A-Za-z0-9]+", sumPrimaryText.strip()) if p]
    while len(varParts) >= 2 and sumParts and varParts[-1].lower() == sumParts[-1].lower():
        varParts.pop()
        sumParts.pop()
    return deriveLeanName(" ".join(varParts), "const")


def qualifyLeanName(localName: str, namespace: str | None) -> str:
    if not namespace:
        return localName
    if localName.startswith("_root_.") or localName.startswith(namespace + "."):
        return localName
    return f"{namespace}.{localName}"


def _leanAttrs(el: t.ElementT) -> dict[str, str]:
    """Return a merged view of Lean attributes on `el` keyed by `bs-lean` / `bs-lean-*`."""
    merged: dict[str, str] = {}
    if el.attrs:
        for k, v in el.attrs.items():
            if k == "data-lean":
                merged["bs-lean"] = v
            elif k.startswith("data-lean-"):
                merged["bs-lean-" + k[10:]] = v
    if el.rareBs:
        for k, v in el.rareBs.items():
            if k == "bs-lean" or k.startswith("bs-lean-"):
                merged[k] = v
    return merged


def hasLeanOptInAttr(attrs: Mapping[str, str] | None) -> bool:
    """Return True if `attrs` has any Lean opt-in attribute (`bs-lean*` or `data-lean*`) other than ignore."""
    if not attrs:
        return False
    if "bs-lean-ignore" in attrs or "data-lean-ignore" in attrs:
        return False
    return any(
        k in ("bs-lean", "data-lean") or k.startswith("bs-lean-") or k.startswith("data-lean-")
        for k in attrs
    )


def elHasLeanOptInAttr(el: t.ElementT) -> bool:
    """Return True if `el` carries any Lean opt-in attribute in `rareBs` or `attrs`, excluding ignore."""
    return hasLeanOptInAttr(_leanAttrs(el))


def _setPublicLeanAttr(el: t.ElementT, suffix: str, value: str) -> None:
    """Reflect a public `data-lean-<suffix>` attribute on `el` and keep `bs-lean-<suffix>` in sync."""
    dataKey = f"data-lean-{suffix}"
    if dataKey in PUBLIC_DATA_LEAN_ATTRS:
        el.set(dataKey, value)
    el.set(f"bs-lean-{suffix}", value)


def _reflectExistingPublicAttrs(el: t.ElementT, attrs: Mapping[str, str]) -> None:
    """Reflect all public `bs-lean-<suffix>` attributes already present on `el` into `el.attrs`."""
    for suffix in _PUBLIC_LEAN_SUFFIXES:
        bsKey = f"bs-lean-{suffix}"
        if bsKey in attrs:
            el.set(f"data-lean-{suffix}", attrs[bsKey])


def extractDataLeanAttrs(el: t.ElementT) -> dict[str, str]:
    """Return a sorted copy of all public `data-lean-*` HTML attributes reflected on `el`."""
    if not el.attrs:
        return {}
    return {
        k: v
        for k, v in sorted(el.attrs.items())
        if k in PUBLIC_DATA_LEAN_ATTRS
    }


@dataclasses.dataclass
class _LeanScope:
    optedIn: bool = False
    ignored: bool = False
    kind: str | None = None
    effect: str | None = None
    memberOf: str | None = None
    contextParams: str | None = None
    elemType: str | None = None
    params: str | None = None
    stateType: str | None = None
    insideAlgo: bool = False
    inStateMachineDl: bool = False
    inStateMachineDt: bool = False

    def childFrom(self, el: t.ElementT, *, inheritContainerAttrs: bool = True) -> _LeanScope:
        attrs = _leanAttrs(el)
        if "bs-lean-ignore" in attrs:
            return _LeanScope(optedIn=False, ignored=True)
        hasLeanAttr = hasLeanOptInAttr(attrs)
        optedIn = self.optedIn or hasLeanAttr
        if not inheritContainerAttrs:
            return _LeanScope(
                optedIn=optedIn,
                ignored=False,
                kind=self.kind,
                effect=self.effect,
                memberOf=self.memberOf,
                contextParams=self.contextParams,
                elemType=self.elemType,
                params=self.params,
                stateType=self.stateType,
                insideAlgo=self.insideAlgo,
                inStateMachineDl=self.inStateMachineDl,
                inStateMachineDt=self.inStateMachineDt,
            )
        newKind = attrs.get("bs-lean-kind", self.kind)
        newParams = attrs.get("bs-lean-params")
        if newParams is None and newKind == self.kind:
            newParams = self.params
        return _LeanScope(
            optedIn=optedIn,
            ignored=False,
            kind=newKind,
            effect=attrs.get("bs-lean-effect", self.effect),
            memberOf=self.memberOf,
            contextParams=attrs.get("bs-lean-context-params", self.contextParams),
            elemType=attrs.get("bs-lean-type", self.elemType),
            params=newParams,
            stateType=attrs.get("bs-lean-state-type", self.stateType),
            insideAlgo=self.insideAlgo,
            inStateMachineDl=self.inStateMachineDl,
            inStateMachineDt=self.inStateMachineDt,
        )


def derivedLeanModule(namespace: str | None) -> str | None:
    """Derive the default generated Lean module name `<Lean-Namespace>.Generated`."""
    ns = (namespace or "").strip()
    return f"{ns}.Generated" if ns else None


def _isValidRelSubDir(path: str) -> bool:
    """Validate a relative repository subdirectory path ('.' or slash-separated segments without '..')."""
    if not path or any(ch.isspace() for ch in path):
        return False
    if path == ".":
        return True
    if path.startswith("/") or path.endswith("/") or "\\" in path:
        return False
    parts = path.split("/")
    return all(part not in ("", ".", "..") for part in parts)


def _validateMetadata(doc: t.SpecT) -> None:
    md = doc.md
    if md.leanNamespace and not isValidLeanIdent(md.leanNamespace):
        m.die(f"Invalid Lean-Namespace identifier '{md.leanNamespace}'.")
    if not _isValidRelSubDir(md.leanRoot):
        m.die(f"Invalid Lean-Root path '{md.leanRoot}'. Expected '.' or a relative directory path.")
    for imp in md.leanImports:
        if not isValidLeanIdent(imp.module):
            m.die(f"Invalid Lean-Import module identifier '{imp.module}'.")
        if not imp.git:
            m.die(f"Invalid Lean-Import git URL '{imp.git}'.")
        if imp.subDir is not None and not _isValidRelSubDir(imp.subDir):
            m.die(f"Invalid Lean-Import subDir '{imp.subDir}'. Expected '.' or a relative directory path.")


def isInsideTheorem(el: t.ElementT, theoremClasses: frozenset[str] = frozenset({"theorem"})) -> bool:
    """Return True if `el` or any ancestor carries a theorem class."""
    cur: t.ElementT | None = el
    while cur is not None:
        if cur.classes and (cur.classes & theoremClasses):
            return True
        cur = cur.parent
    return False


def _stripLeanStringAndCharLiterals(sig: str) -> tuple[str, bool]:
    """Replace Lean string and char literals with spaces; return `(stripped, closed)`."""
    out: list[str] = []
    i = 0
    n = len(sig)
    while i < n:
        ch = sig[i]
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                if sig[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if sig[i] == '"':
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed:
                return ("".join(out), False)
            continue
        if ch == "'" and (i == 0 or not (sig[i - 1].isalnum() or sig[i - 1] in ("_", "'"))):
            j = i + 1
            if j < n and sig[j] == "\\":
                j += 2
                while j < n and sig[j] != "'" and not sig[j].isspace():
                    j += 1
            elif j < n and sig[j] != "'":
                j += 1
            if j < n and sig[j] == "'":
                out.append(" ")
                i = j + 1
                continue
        out.append(ch)
        i += 1
    return ("".join(out), True)


def validateLeanSignature(sig: str) -> str | None:
    """Validate an internal `lean-signature` attribute; return an error reason or `None` if valid."""
    val = sig.strip()
    if not val:
        return "Attribute 'lean-signature' expects a non-empty Lean theorem signature."
    stripped, closed = _stripLeanStringAndCharLiterals(val)
    if not closed:
        return "Attribute 'lean-signature' contains an unterminated string literal."
    stack: list[str] = []
    pairs = {")": "(", "]": "[", "}": "{"}
    for ch in stripped:
        if ch in "([{":
            stack.append(ch)
        elif ch in ")]}":
            if not stack or stack[-1] != pairs[ch]:
                return "Attribute 'lean-signature' has unbalanced delimiters."
            stack.pop()
    if stack:
        return "Attribute 'lean-signature' has unbalanced delimiters."
    if ":=" in stripped or re.search(r"\bsorry\b", stripped):
        return "Attribute 'lean-signature' must not contain ':=' or 'sorry'."
    return None


def _authoredLeanAttrName(el: t.ElementT, bsKey: str) -> str:
    """Return the attribute spelling the author wrote (`data-lean-*` vs `lean-*`)."""
    shortKey = bsKey[3:] if bsKey.startswith("bs-") else bsKey
    dataKey = "data-" + shortKey
    if el.attrs and dataKey in el.attrs:
        return dataKey
    return shortKey


def _checkScopedParamsAndType(el: t.ElementT, attrs: Mapping[str, str], scope: _LeanScope) -> None:
    """Diagnose container-level `lean-params`/`lean-type` that would silently no-op without an active `lean-kind`."""
    if scope.kind is not None:
        return
    for bsKey in ("bs-lean-params", "bs-lean-type"):
        if bsKey in attrs:
            displayKey = _authoredLeanAttrName(el, bsKey)
            m.die(
                f"Scoped '{displayKey}' on <{el.tag}> requires an active 'lean-kind' on this element or an enclosing scope "
                "(otherwise it has no effect on descendant definitions).",
                el=el,
            )


def _validateElementAttrs(
    el: t.ElementT,
    theoremClasses: frozenset[str] = frozenset({"theorem"}),
) -> None:
    if el.attrs:
        for k, v in list(el.attrs.items()):
            if k == "lean" or k.startswith("lean-"):
                m.die(f"Unknown Lean attribute '{k}'.", el=el)
            elif k == "data-lean" or k.startswith("data-lean-"):
                if k in DERIVED_DATA_LEAN_ATTRS:
                    m.die(f"Attribute '{k}' is derived automatically and cannot be specified manually.", el=el)
                elif k not in _INPUT_PUBLIC_DATA_LEAN_ATTRS:
                    m.die(f"Unknown Lean attribute '{k}'.", el=el)
                else:
                    # Mirror explicit `data-lean-*` authoring spellings into `bs-lean-*`
                    # so in-memory consumers still see container attributes after HTML cleanup.
                    bsKey = "bs-lean-" + k[10:]
                    if not el.hasAttr(bsKey):
                        el.set(bsKey, v)

    if el.rareBs:
        for k in list(el.rareBs):
            if (k == "bs-lean" or k.startswith("bs-lean-")) and k not in VALID_BS_LEAN_ATTRS:
                m.die(f"Unknown Lean attribute '{k}'.", el=el)

    attrs = _leanAttrs(el)
    if not attrs:
        return
    for k, v in attrs.items():
        if k not in VALID_BS_LEAN_ATTRS:
            continue
        val = v.strip()
        displayKey = _authoredLeanAttrName(el, k)
        if k == "bs-lean-kind" and val not in VALID_LEAN_KINDS:
            m.die(
                f"Invalid {displayKey} '{val}'. Expected one of: {', '.join(sorted(VALID_LEAN_KINDS))}.",
                el=el,
            )
        elif k == "bs-lean-effect" and val not in VALID_LEAN_EFFECTS:
            m.die(
                f"Invalid {displayKey} '{val}'. Expected one of: {', '.join(sorted(VALID_LEAN_EFFECTS))}.",
                el=el,
            )
        elif k in _IDENT_ATTRS and val and not isValidLeanIdent(val):
            m.die(f"Attribute '{displayKey}' expects a valid Lean identifier, got '{val}'.", el=el)
        elif k == "bs-lean-value-type" and not val:
            m.die(f"Attribute '{displayKey}' expects a non-empty Lean type expression.", el=el)
        elif k == "bs-lean-signature":
            if not isInsideTheorem(el, theoremClasses):
                m.die("Attribute 'lean-signature' is only allowed on theorem elements or items inside a theorem block.", el=el)
            else:
                sigErr = validateLeanSignature(v)
                if sigErr is not None:
                    m.die(sigErr, el=el)
    if "bs-lean-manual" in attrs and "bs-lean-ignore" in attrs:
        m.die("Element cannot have both 'lean-manual' and 'lean-ignore'.", el=el)


def _emitHeadMeta(doc: t.SpecT) -> None:
    if doc.head is None:
        return
    if doc.md.leanNamespace:
        mod = derivedLeanModule(doc.md.leanNamespace)
        assert mod is not None
        doc.head.appendChild(h.E.meta({"name": "lean-module", "content": mod}))
        doc.head.appendChild(h.E.meta({"name": "lean-namespace", "content": doc.md.leanNamespace}))
        doc.head.appendChild(h.E.meta({"name": "lean-root", "content": doc.md.leanRoot}))


def _isNonNormative(el: t.ElementT, informativeClasses: frozenset[str]) -> bool:
    if el.tag in _NON_NORMATIVE_TAGS:
        return True
    if el.classes and (el.classes & (informativeClasses | {"warning", "xxx", "domintro"})):
        return True
    return False


def _isParamDfn(dfn: t.ElementT) -> bool:
    """Return True if `<dfn>` solely wraps a `<var>` (Bikeshed named-parameter definition)."""
    if elHasLeanOptInAttr(dfn):
        return False
    only = dfn.hasOnlyChild()
    return only is not None and only.tag == "var"


def _dfnLocalName(dfn: t.ElementT, kind: str | None, namespace: str | None) -> str:
    attrs = _leanAttrs(dfn)
    explicitName = attrs.get("bs-lean-name")
    if explicitName:
        name = explicitName.strip()
        if namespace and name.startswith(namespace + "."):
            return name[len(namespace) + 1 :]
        return name
    primaryText = h.firstLinkTextFromElement(dfn) or dfn.textContent().strip()
    return deriveLeanName(primaryText, kind)


def _dfnLinkTextKeys(dfn: t.ElementT) -> set[str]:
    keys = {lt.strip().lower() for lt in h.linkTextsFromElement(dfn) if lt.strip()}
    primary = (h.firstLinkTextFromElement(dfn) or dfn.textContent()).strip().lower()
    if primary:
        keys.add(primary)
    return keys


def _linkCandidates(aEl: t.ElementT) -> list[str]:
    cands: list[str] = []
    for attrKey in ("bs-lt", "data-lt"):
        av = aEl.get(attrKey)
        if av:
            cands.extend(x.strip().lower() for x in av.split("|") if x.strip())
    txt = " ".join(aEl.textContent().split()).strip().lower()
    if txt:
        cands.append(txt)
    return cands


def _hasNonIgnoredDfn(el: t.ElementT, informativeClasses: frozenset[str]) -> bool:
    for ch in el.childElements():
        if _isNonNormative(ch, informativeClasses) or ch.hasAttr("bs-lean-ignore"):
            continue
        if ch.tag == "dfn":
            if not _isParamDfn(ch):
                return True
        elif _hasNonIgnoredDfn(ch, informativeClasses):
            return True
    return False


def _dlHasDfnDt(dlEl: t.ElementT, informativeClasses: frozenset[str]) -> bool:
    for ch in dlEl.childElements():
        if ch.tag != "dt" or _isNonNormative(ch, informativeClasses) or ch.hasAttr("bs-lean-ignore"):
            continue
        if _hasNonIgnoredDfn(ch, informativeClasses):
            return True
    return False


def _hasStateMachineDl(container: t.ElementT, informativeClasses: frozenset[str]) -> bool:
    """Return True if `container` has a `<dl>` with `<dt><dfn>` introduced by a 'state machine' `<p>` or `class=switch`."""
    children = list(container.childElements())
    for idx, ch in enumerate(children):
        if _isNonNormative(ch, informativeClasses) or ch.hasAttr("bs-lean-ignore"):
            continue
        if ch.tag == "dl" and _dlHasDfnDt(ch, informativeClasses):
            if ch.classes and "switch" in ch.classes:
                return True
            for prev in reversed(children[:idx]):
                if _isNonNormative(prev, informativeClasses) or prev.hasAttr("bs-lean-ignore"):
                    continue
                if prev.tag == "p":
                    if re.search(r"\bstate\s+machine\b", prev.textContent(), flags=re.I):
                        return True
                    break
        elif ch.tag in ("ol", "ul", "li", "div", "section"):
            if _hasStateMachineDl(ch, informativeClasses):
                return True
    return False


def inferContainerKind(
    el: t.ElementT,
    informativeClasses: frozenset[str] = frozenset({"note", "example", "non-normative", "informative"}),
) -> str | None:
    """Infer `lean-kind` for a container (`div[data-algorithm]`, `table`, `dl`, `ul`) from DOM structure."""
    tag = el.tag
    if tag == "div" and el.hasAttr("data-algorithm"):
        return "state-machine" if _hasStateMachineDl(el, informativeClasses) else "algorithm"
    if tag == "table":
        firstTr: t.ElementT | None = None
        for ch in el.childElements():
            if _isNonNormative(ch, informativeClasses) or ch.hasAttr("bs-lean-ignore"):
                continue
            if ch.tag == "tr":
                firstTr = ch
                break
            if ch.tag in ("thead", "tbody"):
                for sub in ch.childElements():
                    if sub.tag == "tr" and not _isNonNormative(sub, informativeClasses) and not sub.hasAttr("bs-lean-ignore"):
                        firstTr = sub
                        break
                if firstTr is not None:
                    break
        if firstTr is not None:
            for cell in firstTr.childElements():
                if cell.tag != "th" or _isNonNormative(cell, informativeClasses) or cell.hasAttr("bs-lean-ignore"):
                    continue
                for aEl in cell.iterElements("a"):
                    if aEl.classes and "self-link" in aEl.classes:
                        continue
                    return "lookup-table"
        if _leanAttrs(el).get("bs-lean-name") and _hasNonIgnoredDfn(el, informativeClasses):
            return "enum"
        return None
    if tag == "dl":
        if not _leanAttrs(el).get("bs-lean-name") or not _dlHasDfnDt(el, informativeClasses):
            return None
        for ch in el.childElements():
            if ch.tag == "dd" and not _isNonNormative(ch, informativeClasses) and not ch.hasAttr("bs-lean-ignore"):
                if re.search(r"\binitially\b", ch.textContent(), flags=re.I):
                    return "struct"
        return "enum"
    if tag == "ul":
        if _leanAttrs(el).get("bs-lean-name") and _hasNonIgnoredDfn(el, informativeClasses):
            return "enum"
        return None
    return None


if t.TYPE_CHECKING:
    _InlineItem: t.TypeAlias = tuple[str, str, t.ElementT | None]


def _flattenSentenceTokens(
    pEl: t.ElementT,
    informativeClasses: frozenset[str],
) -> list[list[_InlineItem]]:
    """Flatten inline markup in `pEl` into sentences of `(kind, text, element)` tuples."""
    raw: list[_InlineItem] = []

    def walk(node: t.ElementT) -> None:
        for ch in node.children:
            if isinstance(ch, str):
                raw.append(("text", ch, None))
                continue
            if _isNonNormative(ch, informativeClasses) or ch.hasAttr("bs-lean-ignore"):
                continue
            if ch.tag in ("ol", "ul", "dl", "table", "div", "section"):
                continue
            if ch.tag == "a":
                if ch.classes and "self-link" in ch.classes:
                    continue
                raw.append(("a", " ".join(ch.textContent().split()), ch))
            elif ch.tag == "dfn":
                if _isParamDfn(ch):
                    raw.append(("var", " ".join(ch.textContent().split()), ch))
                else:
                    raw.append(("dfn", " ".join(ch.textContent().split()), ch))
            elif ch.tag == "var":
                raw.append(("var", " ".join(ch.textContent().split()), ch))
            elif ch.tag == "code":
                hasInner = any(
                    not isinstance(sub, str) and sub.tag in ("a", "dfn", "var")
                    for sub in ch.children
                )
                if hasInner:
                    walk(ch)
                else:
                    raw.append(("code", ch.textContent(), ch))
            else:
                walk(ch)

    walk(pEl)
    sents: list[list[_InlineItem]] = []
    cur: list[_InlineItem] = []
    for kind, val, el in raw:
        if kind != "text":
            cur.append((kind, val, el))
            continue
        parts = re.split(r"(?<!\be\.g)(?<!\bi\.e)\.(?:\s+|$)", val)
        for idx, part in enumerate(parts):
            cleaned = " ".join(part.split())
            if cleaned:
                cur.append(("text", cleaned, None))
            if idx < len(parts) - 1:
                if cur:
                    sents.append(cur)
                    cur = []
    if cur:
        sents.append(cur)
    return sents


def _isForm1UnitSentence(after: Sequence[_InlineItem]) -> bool:
    afterText = " ".join(v for k, v, _ in after if k == "text")
    if not (
        re.match(r"^(?:is|are)\b", afterText, flags=re.I)
        and re.search(r"\bfollowed\s+by\b", afterText, flags=re.I)
    ):
        return False
    if re.search(r"\breturn\b", afterText, flags=re.I):
        return False
    cps = re.findall(r"U\+[0-9A-Fa-f]{4,6}", afterText)
    return len(cps) == 1 and any(k == "a" for k, _, _ in after)


def _isNegatedSiblingDfn(dfn: t.ElementT, sameParaDfns: Sequence[t.ElementT]) -> bool:
    if len(sameParaDfns) < 2:
        return False
    primary = (h.firstLinkTextFromElement(dfn) or dfn.textContent()).strip().lower()
    negStem: str | None = None
    if primary.startswith("is not "):
        negStem = "is " + primary[len("is not ") :]
    elif primary.startswith("does not "):
        negStem = primary[len("does not ") :]
    if negStem is None:
        return False
    for other in sameParaDfns:
        if other is dfn:
            break
        oKeys = _dfnLinkTextKeys(other)
        if negStem in oKeys:
            return True
    return False


def inferDfnKind(
    dfn: t.ElementT,
    pEl: t.ElementT | None,
    *,
    hasOl: bool = False,
    informativeClasses: frozenset[str] = frozenset({"note", "example", "non-normative", "informative"}),
    setFamilyForMap: Mapping[str, str] | None = None,
    unitForSet: frozenset[str] = frozenset(),
    lookupTableRefs: frozenset[str] = frozenset(),
    sameParaDfns: Sequence[t.ElementT] = (),
) -> str | None:
    """Infer `lean-kind` for a non-manual, non-field `<dfn>` from surrounding prose and DOM structure."""
    if dfn.tag in _HEADING_LEVELS and dfn.hasAttr("data-algorithm"):
        return "algorithm"
    if pEl is None:
        return "algorithm" if hasOl else None

    sents = _flattenSentenceTokens(pEl, informativeClasses)
    sent: list[_InlineItem] | None = None
    dfnIdx = -1
    for s in sents:
        for i, (k, _, el) in enumerate(s):
            if k == "dfn" and el is dfn:
                sent = s
                dfnIdx = i
                break
        if sent is not None:
            break
    if sent is None:
        return "algorithm" if hasOl else "predicate"

    before = sent[:dfnIdx]
    after = sent[dfnIdx + 1 :]
    beforeText = " ".join(v for k, v, _ in before if k == "text").strip()
    afterText = " ".join(v for k, v, _ in after if k == "text").strip()
    afterFull = " ".join(v for k, v, _ in after if k in ("text", "a", "code", "var")).strip()
    hasVarInSent = any(k == "var" for k, _, _ in sent)

    # 1. `struct`: `<dfn>X</dfn> is a(n) [<a>struct</a> | struct]`
    if (
        len(after) >= 2
        and after[0][0] == "text"
        and re.match(r"^is\s+an?$", after[0][1], flags=re.I)
        and after[1][0] == "a"
        and after[1][2] is not None
        and "struct" in _linkCandidates(after[1][2])
    ) or re.match(r"^is\s+an?\s+struct(?:\b|$)", afterText, flags=re.I):
        return "struct"

    # 2. `sum`: `<dfn>X</dfn> is either ...` with a sibling `<dfn for="X">` in the same paragraph
    if re.search(r"\bis\s+either\b", afterText, flags=re.I) and sameParaDfns:
        myKeys = _dfnLinkTextKeys(dfn)
        for other in sameParaDfns:
            if other is dfn:
                continue
            forAttr = other.get("data-dfn-for") or ""
            forSet = {f.strip().lower() for f in forAttr.split(",") if f.strip()}
            if forSet & myKeys:
                return "sum"

    # 3. `set-family`: `<dfn>X</dfn> is a(n) <a>set</a> of <a>code points|bytes|...</a>` or `<dfn>X</dfn> is one of:`
    if (
        re.match(
            r"^is\s+an?\s+set\s+of\s+(?:code\s+points?|bytes?|chars?|characters?|scalar\s+values?)\b",
            afterFull,
            flags=re.I,
        )
        and not re.search(r"\b(?:consisting|in\s+the\s+range)\b|U\+[0-9A-Fa-f]{4}|0x[0-9A-Fa-f]{2}", afterFull, flags=re.I)
    ) or re.match(r"^is\s+one\s+of\s*:?$", afterFull, flags=re.I):
        return "set-family"

    # 4. `unit`: escaped atom (`consisting of U+XXXX followed by ...`) or composite (`are <a>...</a> and <a>escaped-unit</a>`)
    if _isForm1UnitSentence(after):
        return "unit"
    if (
        unitForSet
        and re.match(r"^(?:are|is)\b", afterText, flags=re.I)
        and not re.search(r"U\+[0-9A-Fa-f]{4,6}|0x[0-9A-Fa-f]{2}", afterText)
    ):
        aRefs = [el for k, _, el in after if k == "a" and el is not None]
        if len(aRefs) >= 2:
            for aEl in aRefs:
                for cand in _linkCandidates(aEl):
                    if cand in unitForSet or (cand.endswith("s") and cand[:-1] in unitForSet):
                        return "unit"

    # 5. `lookup-table`: column-linked definition (referenced by a lookup table's `<th><a>` or `in the first/second column`)
    if lookupTableRefs and (_dfnLinkTextKeys(dfn) & lookupTableRefs):
        return "lookup-table"
    if re.search(
        r"\bin\s+the\s+(?:first|second|third|\d+(?:st|nd|rd|th))\s+column\b",
        afterText,
        flags=re.I,
    ):
        return "lookup-table"

    # 6. `alias`: synonym, converse parenthetical, `To <dfn> ... is to <a>...</a>`, or negated sibling `<dfn>`
    if re.search(r"\bsynonym\s+for\b", afterText, flags=re.I):
        return "alias"
    if re.search(r"\([^)]*\bconversely\b[^)]*$", beforeText, flags=re.I):
        return "alias"
    if not hasOl and re.match(r"^to\b", beforeText, flags=re.I) and not re.search(r"\breturn\b", afterText, flags=re.I):
        for idxA, (kA, vA, _) in enumerate(after):
            if (
                kA == "text"
                and re.search(r"\bis\s+to$", vA, flags=re.I)
                and idxA + 1 < len(after)
                and after[idxA + 1][0] == "a"
            ):
                return "alias"
    if _isNegatedSiblingDfn(dfn, sameParaDfns):
        return "alias"

    # 7. `algorithm`: `<ol>`-backed or imperative `To ...`
    if hasOl or re.match(r"^to\b", beforeText, flags=re.I):
        return "algorithm"

    # 8. `const`: `The <dfn>X</dfn> is "<code>...</code>"` (or single scalar literal with no refs/vars/disjunctions)
    if (
        not hasVarInSent
        and not any(k == "a" for k, _, _ in after)
        and re.match(r"^the$", beforeText, flags=re.I)
        and re.match(r"^is\b", afterText, flags=re.I)
    ):
        codes = [v for k, v, _ in after if k == "code"]
        restText = re.sub(r'^is\b\s*"?', "", afterText, flags=re.I).strip(' "')
        if len(codes) == 1 and not restText:
            return "const"
        if not codes and not re.search(r",|\b(?:or|and|not|if|whose|in\s+the\s+range)\b", restText, flags=re.I):
            if re.match(r"^(?:U\+[0-9A-Fa-f]{4,6}|0x[0-9A-Fa-f]{2}|-?\d+|true|false)$", restText, flags=re.I):
                return "const"

    # 9. `set`: member of a `set-family`, or char/byte literal membership expression
    if setFamilyForMap and _inferSetFamilyMemberOf(pEl, dfn, setFamilyForMap) is not None:
        return "set"
    if not hasVarInSent and re.match(r"^(?:is|are)\b", afterText, flags=re.I):
        if not re.search(
            r"\b(?:whose|if|that\s+is|of\s+which|consisting|followed\s+by|return|replace|remove|increase|subtract|number\s+of|two\s+code\s+points)\b",
            afterText,
            flags=re.I,
        ) and re.search(r"U\+[0-9A-Fa-f]{4,6}|0x[0-9A-Fa-f]{2}", afterText):
            return "set"

    # 10. `algorithm`: value-returning declarative definition (`is the result of ...`, `The <dfn> ... <var> ... is the ...`, or explicit non-Bool `lean-ret`)
    retAttr = _leanAttrs(dfn).get("bs-lean-ret")
    if retAttr and retAttr.strip() != "Bool":
        return "algorithm"
    if re.search(r"\bis\s+the\s+result\s+of\b", afterText, flags=re.I):
        return "algorithm"
    if (
        beforeText.endswith(("'s", "\u2019s"))
        and re.match(r"^is\s+(?:the|a|an)\b", afterText, flags=re.I)
        and not re.search(r"\bif\b", afterText, flags=re.I)
    ):
        return "algorithm"
    if (
        re.match(r"^the$", beforeText, flags=re.I)
        and hasVarInSent
        and not re.search(r"\b(?:if|that\s+is|number\s+of)\b", afterText, flags=re.I)
        and re.search(r"\bis\s+the\b", afterText, flags=re.I)
    ):
        return "algorithm"

    # 11. Default declarative predicate
    return "predicate"


def _nextNormativeTag(
    children: Sequence[t.ElementT],
    idx: int,
    informativeClasses: frozenset[str],
) -> str | None:
    """Return the tag of the next non-normative-filtered sibling after `children[idx]` before a section boundary."""
    for nxt in children[idx + 1 :]:
        if nxt.tag in _HEADING_LEVELS or nxt.tag in ("hr", "section"):
            return None
        if _isNonNormative(nxt, informativeClasses):
            continue
        if nxt.hasAttr("bs-lean-ignore"):
            return None
        return nxt.tag
    return None


def _collectLocalParents(
    doc: t.SpecT,
    container: t.ElementT,
    parentScope: _LeanScope,
    informativeClasses: frozenset[str],
    structForMap: dict[str, str],
    setFamilyForMap: dict[str, str],
    unitForSet: set[str],
    lookupTableRefs: set[str],
) -> None:
    """Pre-pass collecting local opted-in `struct`, `set-family`, Form-1 `unit`, and `lookup-table` header refs."""
    headingStack: list[tuple[int, _LeanScope]] = []

    def currentScope() -> _LeanScope:
        return headingStack[-1][1] if headingStack else parentScope

    children = list(container.childElements())
    for idx, child in enumerate(children):
        tag = child.tag
        if tag in _HEADING_LEVELS:
            level = _HEADING_LEVELS[tag]
            while headingStack and headingStack[-1][0] >= level:
                headingStack.pop()
            base = currentScope()
            attrs = _leanAttrs(child)
            if "bs-lean-ignore" in attrs:
                headingStack.append((level, _LeanScope(optedIn=False, ignored=True)))
            elif child.hasAttr("data-dfn-type"):
                if base.optedIn or hasLeanOptInAttr(attrs):
                    k = attrs.get("bs-lean-kind") or base.kind
                    if k in ("struct", "set-family") and "bs-lean-manual" not in attrs:
                        localNm = _dfnLocalName(child, k, doc.md.leanNamespace)
                        target = structForMap if k == "struct" else setFamilyForMap
                        for lt in _dfnLinkTextKeys(child):
                            target[lt] = localNm
            elif hasLeanOptInAttr(attrs):
                headingStack.append((level, base.childFrom(child)))
            continue

        scope = currentScope()
        if _isNonNormative(child, informativeClasses):
            continue
        attrs = _leanAttrs(child)
        if "bs-lean-ignore" in attrs:
            continue

        if tag == "table" and (scope.optedIn or hasLeanOptInAttr(attrs)):
            tKind = attrs.get("bs-lean-kind") or inferContainerKind(child, informativeClasses) or scope.kind
            if tKind == "lookup-table":
                for th in child.iterElements("th"):
                    if _isNonNormative(th, informativeClasses) or th.hasAttr("bs-lean-ignore"):
                        continue
                    for aEl in th.iterElements("a"):
                        if aEl.classes and "self-link" in aEl.classes:
                            continue
                        lookupTableRefs.update(_linkCandidates(aEl))
            continue

        if tag == "p":
            pScope = scope.childFrom(child, inheritContainerAttrs=False)
            dfns = _collectNonIgnoredDfns(child, informativeClasses)
            pKind = attrs.get("bs-lean-kind") if len(dfns) == 1 else None
            hasOl = _nextNormativeTag(children, idx, informativeClasses) == "ol"
            for dfn in dfns:
                dAttrs = _leanAttrs(dfn)
                if not (pScope.optedIn or hasLeanOptInAttr(dAttrs)) or "bs-lean-manual" in dAttrs:
                    continue
                k = dAttrs.get("bs-lean-kind") or pKind or pScope.kind
                if k is None:
                    k = inferDfnKind(
                        dfn,
                        child,
                        hasOl=hasOl,
                        informativeClasses=informativeClasses,
                        sameParaDfns=dfns,
                    )
                if k in ("struct", "set-family"):
                    localNm = _dfnLocalName(dfn, k, doc.md.leanNamespace)
                    target = structForMap if k == "struct" else setFamilyForMap
                    for lt in _dfnLinkTextKeys(dfn):
                        target[lt] = localNm
                elif k == "unit":
                    for lt in _dfnLinkTextKeys(dfn):
                        unitForSet.add(lt)
            continue

        if tag in _CONTAINER_SCOPING_TAGS or tag in ("main", "tbody", "thead", "tfoot", "td", "th"):
            _collectLocalParents(
                doc,
                child,
                scope.childFrom(child),
                informativeClasses,
                structForMap,
                setFamilyForMap,
                unitForSet,
                lookupTableRefs,
            )


def _textBeforeElement(root: t.ElementT, target: t.ElementT) -> tuple[str, bool]:
    """Collect plain text inside `root` strictly preceding `target`."""
    parts: list[str] = []
    for ch in root.children:
        if isinstance(ch, str):
            parts.append(ch)
        elif ch is target:
            return "".join(parts), True
        else:
            sub, found = _textBeforeElement(ch, target)
            parts.append(sub)
            if found:
                return "".join(parts), True
    return "".join(parts), False


def _inferStructFieldMemberOf(
    pEl: t.ElementT,
    dfnEl: t.ElementT,
    structForMap: Mapping[str, str],
    *,
    sameParaStructName: str | None = None,
) -> str | None:
    """Infer parent struct local name for a paragraph-style `<dfn for="struct">field</dfn>`."""
    dAttrs = _leanAttrs(dfnEl)
    if (
        "bs-lean-ignore" in dAttrs
        or "bs-lean-kind" in dAttrs
        or "bs-lean-manual" in dAttrs
        or "bs-lean-ret" in dAttrs
        or "bs-lean-params" in dAttrs
        or _isParamDfn(dfnEl)
    ):
        return None
    forAttr = dfnEl.get("data-dfn-for") or ""
    forSet = [f.strip().lower() for f in forAttr.split(",") if f.strip()]
    memberOf = next((structForMap[f] for f in forSet if f in structForMap), None)
    if memberOf is None:
        return None
    if sameParaStructName == memberOf:
        return memberOf
    beforeRaw, found = _textBeforeElement(pEl, dfnEl)
    if not found:
        return None
    before = " ".join(beforeRaw.split())
    if re.match(r"^to\b", before, flags=re.I):
        return None
    # Guard against declarative predicates (`A <a>Struct</a> has a <dfn for=struct>X</dfn> if ...`).
    pAllText = " ".join(pEl.textContent().split())
    afterRaw = pAllText[len(before) :] if pAllText.startswith(before) else pAllText
    if re.search(r"\bif\b", afterRaw, flags=re.I):
        return None
    if before.endswith(("'s", "\u2019s")):
        return memberOf
    if re.search(r"\bhas\s+(?:an?\s+(?:associated\s+)?|the\s+)$", before, flags=re.I):
        return memberOf
    return None


def _inferSetFamilyMemberOf(
    pEl: t.ElementT,
    dfnEl: t.ElementT,
    setFamilyForMap: Mapping[str, str],
) -> str | None:
    """Infer `set-family` parent name from `... <dfn>X</dfn> is a(n) <a>set-family</a> ...`."""
    if not setFamilyForMap:
        return None
    seenDfn = False
    afterTextParts: list[str] = []
    for ch in pEl.children:
        if not seenDfn:
            if ch is dfnEl:
                seenDfn = True
            elif not isinstance(ch, str) and any(el is dfnEl for el in ch.iterElements("dfn")):
                seenDfn = True
            continue
        if isinstance(ch, str):
            afterTextParts.append(ch)
            if "." in ch:
                break
        elif ch.tag == "a":
            between = " ".join("".join(afterTextParts).split())
            if re.search(r"\bis\s+an?\s*$", between, flags=re.I):
                cands: list[str] = []
                for attrKey in ("bs-lt", "data-lt"):
                    av = ch.get(attrKey)
                    if av:
                        cands.extend(x.strip().lower() for x in av.split("|") if x.strip())
                txt = " ".join(ch.textContent().split()).strip().lower()
                if txt:
                    cands.append(txt)
                for c in cands:
                    if c in setFamilyForMap:
                        return setFamilyForMap[c]
            afterTextParts.append(ch.textContent())
        else:
            afterTextParts.append(ch.textContent())
            if "." in ch.textContent():
                break
    return None


def _normalizeDfn(
    doc: t.SpecT,
    dfn: t.ElementT,
    scope: _LeanScope,
    *,
    inferredKind: str | None = None,
    inferredFieldMemberOf: str | None = None,
    inferredSetFamilyMemberOf: str | None = None,
) -> None:
    attrs = _leanAttrs(dfn)
    if "bs-lean-ignore" in attrs or _isParamDfn(dfn):
        return
    ownLean = hasLeanOptInAttr(attrs)
    isStateDt = scope.inStateMachineDt and "bs-lean-manual" not in attrs
    if not (scope.optedIn or ownLean or inferredFieldMemberOf is not None or isStateDt):
        return

    # Record internal opt-in marker in `rareBs` (never serialized as `data-lean=""`).
    if "bs-lean" not in attrs:
        dfn.set("bs-lean", "")

    _reflectExistingPublicAttrs(dfn, attrs)

    refinedType = attrs.get("bs-lean-refined-type")
    if refinedType and "bs-lean-value-type" not in attrs:
        qualRefined = qualifyLeanName(refinedType.strip(), doc.md.leanNamespace)
        _setPublicLeanAttr(dfn, "value-type", qualRefined)
        attrs["bs-lean-value-type"] = qualRefined

    manual = attrs.get("bs-lean-manual")
    if manual is not None:
        kind = attrs.get("bs-lean-kind")
        if kind is None and scope.kind is not None:
            kind = scope.kind
            _setPublicLeanAttr(dfn, "kind", kind)
        if scope.effect is not None and "bs-lean-effect" not in attrs and kind in ("algorithm", "state-machine"):
            _setPublicLeanAttr(dfn, "effect", scope.effect)
        if (
            scope.contextParams is not None
            and "bs-lean-context-params" not in attrs
            and kind in ("algorithm", "state-machine", "grammar", "predicate")
        ):
            _setPublicLeanAttr(dfn, "context-params", scope.contextParams)
        manualTarget = manual.strip()
        if "bs-lean-name" not in attrs and manualTarget:
            _setPublicLeanAttr(dfn, "name", manualTarget)
        # Derive `data-lean-member-of` for qualified manual constructors (`Ns.Parent.ctor`) when `lean-ctor` is present.
        if "bs-lean-ctor" in attrs and "bs-lean-member-of" not in attrs and "." in manualTarget:
            parentType = manualTarget.split(".")[-2]
            if parentType and parentType[0].isupper() and isValidLeanIdent(parentType):
                _setPublicLeanAttr(dfn, "member-of", parentType)
        # Never prepend Lean-Namespace or auto-attach generated module to lean-manual bindings.
        return

    isStructField = inferredFieldMemberOf is not None or (
        scope.kind == "struct" and scope.memberOf is not None and "bs-lean-kind" not in attrs
    )

    kind = attrs.get("bs-lean-kind")
    if kind is None:
        if isStateDt:
            kind = "enum"
        elif scope.kind is not None and not isStructField:
            kind = scope.kind
        elif inferredKind is not None and not isStructField:
            kind = inferredKind
        elif "bs-lean-ctor" in attrs:
            kind = "enum"
        if kind is not None and not isStructField:
            _setPublicLeanAttr(dfn, "kind", kind)

    effect = attrs.get("bs-lean-effect") or scope.effect
    if effect is not None and "bs-lean-effect" not in attrs and kind in ("algorithm", "state-machine"):
        _setPublicLeanAttr(dfn, "effect", effect)

    if (
        scope.contextParams is not None
        and "bs-lean-context-params" not in attrs
        and kind in ("algorithm", "state-machine", "grammar", "predicate")
    ):
        _setPublicLeanAttr(dfn, "context-params", scope.contextParams)

    if (
        scope.params is not None
        and "bs-lean-params" not in attrs
        and kind is not None
        and kind == scope.kind
        and not isStructField
    ):
        _setPublicLeanAttr(dfn, "params", scope.params)

    if (
        scope.elemType is not None
        and "bs-lean-type" not in attrs
        and kind is not None
        and kind == scope.kind
        and not isStructField
    ):
        _setPublicLeanAttr(dfn, "type", scope.elemType)

    primaryText = h.firstLinkTextFromElement(dfn) or dfn.textContent().strip()
    memberOf = (
        attrs.get("bs-lean-member-of")
        or inferredFieldMemberOf
        or (scope.stateType if isStateDt else None)
        or inferredSetFamilyMemberOf
        or scope.memberOf
    )

    if isStructField:
        derivedField = deriveLeanName(primaryText, "const")
        _setPublicLeanAttr(dfn, "field", derivedField)
        attrs["bs-lean-field"] = derivedField
    if memberOf is not None and "bs-lean-member-of" not in attrs and (
        isStructField or isStateDt or "bs-lean-ctor" in attrs or kind in ("set", "enum")
    ):
        _setPublicLeanAttr(dfn, "member-of", memberOf)

    if isStateDt and "bs-lean-ctor" not in attrs:
        stateCtor = deriveSumCtorName(primaryText, "state")
        if stateCtor:
            _setPublicLeanAttr(dfn, "ctor", stateCtor)
            attrs["bs-lean-ctor"] = stateCtor

    # Compute normalized `data-lean-name`.
    explicitName = attrs.get("bs-lean-name")
    if explicitName:
        localName = explicitName.strip()
    elif "bs-lean-field" in attrs and memberOf:
        localName = f"{memberOf}.{attrs['bs-lean-field'].strip()}"
    elif "bs-lean-ctor" in attrs and memberOf and kind not in ("set", "set-family"):
        localName = f"{memberOf}.{attrs['bs-lean-ctor'].strip()}"
    else:
        if memberOf and kind == "enum":
            ctorName = deriveLeanName(primaryText, "const")
            localName = f"{memberOf}.{ctorName}"
        elif memberOf and kind == "set-family":
            localName = deriveLeanName(primaryText, "set")
        else:
            localName = deriveLeanName(primaryText, kind)

    qualName = qualifyLeanName(localName, doc.md.leanNamespace)
    _setPublicLeanAttr(dfn, "name", qualName)

    defaultMod = derivedLeanModule(doc.md.leanNamespace)
    if defaultMod:
        _setPublicLeanAttr(dfn, "module", defaultMod)


def _normalizeAnonymousAlgoDiv(doc: t.SpecT, div: t.ElementT, scope: _LeanScope) -> None:
    attrs = _leanAttrs(div)
    if "bs-lean-ignore" in attrs:
        return
    ownLean = hasLeanOptInAttr(attrs)
    if not (scope.optedIn or ownLean):
        return

    # Mark as an opted-in anonymous `<div algorithm>` host for cleanup preservation.
    if "bs-lean" not in attrs:
        div.set("bs-lean", "")
    div.set("bs-anonymous-lean-algo", "")

    _reflectExistingPublicAttrs(div, attrs)

    manual = attrs.get("bs-lean-manual")
    if manual is not None:
        if "bs-lean-name" not in attrs and manual.strip():
            _setPublicLeanAttr(div, "name", manual.strip())
        return

    kind = attrs.get("bs-lean-kind") or scope.kind or "algorithm"
    if "bs-lean-kind" not in attrs:
        _setPublicLeanAttr(div, "kind", kind)
    if scope.effect is not None and "bs-lean-effect" not in attrs and kind in ("algorithm", "state-machine"):
        _setPublicLeanAttr(div, "effect", scope.effect)
    if scope.contextParams is not None and "bs-lean-context-params" not in attrs:
        _setPublicLeanAttr(div, "context-params", scope.contextParams)

    explicitName = attrs.get("bs-lean-name")
    if explicitName:
        localName = explicitName.strip()
    else:
        algoLabel = div.get("data-algorithm") or div.get("id") or "algorithm"
        localName = deriveLeanName(algoLabel, kind)
    _setPublicLeanAttr(div, "name", qualifyLeanName(localName, doc.md.leanNamespace))
    defaultMod = derivedLeanModule(doc.md.leanNamespace)
    if defaultMod:
        _setPublicLeanAttr(div, "module", defaultMod)


def _collectNonIgnoredDfns(el: t.ElementT, informativeClasses: frozenset[str]) -> list[t.ElementT]:
    found: list[t.ElementT] = []
    for child in el.childElements():
        if _isNonNormative(child, informativeClasses):
            continue
        if child.hasAttr("bs-lean-ignore"):
            continue
        if child.tag == "dfn":
            if not _isParamDfn(child):
                found.append(child)
        elif child.tag not in ("ol", "ul", "dl", "table", "div", "section"):
            found.extend(_collectNonIgnoredDfns(child, informativeClasses))
    return found


def _walkScope(
    doc: t.SpecT,
    container: t.ElementT,
    parentScope: _LeanScope,
    informativeClasses: frozenset[str],
    structForMap: Mapping[str, str],
    setFamilyForMap: Mapping[str, str],
    unitForSet: frozenset[str],
    lookupTableRefs: frozenset[str],
) -> None:
    # Heading stack holds `(headingLevel, scopeAfterHeading)` for flat heading-based sections.
    headingStack: list[tuple[int, _LeanScope]] = []

    def currentScope() -> _LeanScope:
        return headingStack[-1][1] if headingStack else parentScope

    children = list(container.childElements())
    for idx, child in enumerate(children):
        tag = child.tag
        if tag in _HEADING_LEVELS:
            level = _HEADING_LEVELS[tag]
            while headingStack and headingStack[-1][0] >= level:
                headingStack.pop()
            base = currentScope()
            attrs = _leanAttrs(child)
            if "bs-lean-ignore" in attrs:
                headingStack.append((level, _LeanScope(optedIn=False, ignored=True)))
            elif child.hasAttr("data-dfn-type"):
                # Heading-hosted `<hN dfn>` / `<hN dfn algorithm>`: normalize the heading itself
                # as a definition without propagating its dfn-specific attrs into the section scope.
                if base.optedIn or hasLeanOptInAttr(attrs):
                    if child.hasAttr("data-algorithm") and "bs-lean-kind" not in attrs and "bs-lean-manual" not in attrs:
                        child.set("bs-lean-kind", "algorithm")
                    _normalizeDfn(doc, child, base)
            elif hasLeanOptInAttr(attrs):
                newHeadingScope = base.childFrom(child)
                _checkScopedParamsAndType(child, attrs, newHeadingScope)
                headingStack.append((level, newHeadingScope))
            continue

        scope = currentScope()
        if _isNonNormative(child, informativeClasses):
            continue
        attrs = _leanAttrs(child)
        if "bs-lean-ignore" in attrs:
            continue

        if tag == "dfn":
            _normalizeDfn(doc, child, scope)
            continue

        if tag == "p":
            pScope = scope.childFrom(child, inheritContainerAttrs=False)
            dfns = _collectNonIgnoredDfns(child, informativeClasses)
            hasOl = _nextNormativeTag(children, idx, informativeClasses) == "ol"
            if len(dfns) == 1:
                targetDfn = dfns[0]
                targetAttrs = _leanAttrs(targetDfn)
                targetOwnLean = hasLeanOptInAttr(targetAttrs)
                for propAttr in _SINGLE_DFN_PROP_ATTRS:
                    if propAttr == "bs-lean-manual" and targetOwnLean:
                        continue
                    if propAttr in attrs and propAttr not in targetAttrs:
                        targetDfn.set(propAttr, attrs[propAttr])

            def _resolveDfnKind(d: t.ElementT) -> str | None:
                dA = _leanAttrs(d)
                if "bs-lean-manual" in dA:
                    return dA.get("bs-lean-kind") or pScope.kind
                explicit = dA.get("bs-lean-kind") or pScope.kind
                if explicit is not None:
                    return explicit
                if not (pScope.optedIn or hasLeanOptInAttr(dA)):
                    return None
                return inferDfnKind(
                    d,
                    child,
                    hasOl=hasOl,
                    informativeClasses=informativeClasses,
                    setFamilyForMap=setFamilyForMap,
                    unitForSet=unitForSet,
                    lookupTableRefs=lookupTableRefs,
                    sameParaDfns=dfns,
                )

            sumDfns = [
                d
                for d in dfns
                if "bs-lean-manual" not in _leanAttrs(d) and _resolveDfnKind(d) == "sum"
            ]
            if len(sumDfns) == 1:
                sumDfn = sumDfns[0]
                _normalizeDfn(doc, sumDfn, pScope, inferredKind="sum")
                sumQualName = sumDfn.get("data-lean-name") or ""
                ns = doc.md.leanNamespace
                sumLocalName = (
                    sumQualName[len(ns) + 1 :]
                    if (ns and sumQualName.startswith(ns + "."))
                    else sumQualName.split(".")[-1]
                )
                sumPrimary = h.firstLinkTextFromElement(sumDfn) or sumDfn.textContent().strip()
                sumTexts = _dfnLinkTextKeys(sumDfn)
                for dfn in dfns:
                    if dfn is sumDfn:
                        continue
                    dAttrs = _leanAttrs(dfn)
                    forAttr = dfn.get("data-dfn-for") or ""
                    forSet = {f.strip().lower() for f in forAttr.split(",") if f.strip()}
                    if sumLocalName and (forSet & sumTexts):
                        if "bs-lean" not in dAttrs:
                            dfn.set("bs-lean", "")
                        if "bs-lean-kind" not in dAttrs:
                            dfn.set("bs-lean-kind", "sum")
                        if "bs-lean-member-of" not in dAttrs:
                            dfn.set("bs-lean-member-of", sumLocalName)
                        if "bs-lean-ctor" not in dAttrs:
                            varText = h.firstLinkTextFromElement(dfn) or dfn.textContent().strip()
                            dfn.set("bs-lean-ctor", deriveSumCtorName(varText, sumPrimary))
                    _normalizeDfn(doc, dfn, pScope)
                continue

            sameParaStruct: str | None = None
            for d in dfns:
                dA = _leanAttrs(d)
                if "bs-lean-manual" not in dA and _resolveDfnKind(d) == "struct":
                    sameParaStruct = _dfnLocalName(d, "struct", doc.md.leanNamespace)
                    break
            for dfn in dfns:
                fieldMem: str | None = None
                if not scope.insideAlgo:
                    fieldMem = _inferStructFieldMemberOf(child, dfn, structForMap, sameParaStructName=sameParaStruct)
                famMem: str | None = None
                dA = _leanAttrs(dfn)
                infKind: str | None = None
                if fieldMem is None and "bs-lean-manual" not in dA and "bs-lean-kind" not in dA and pScope.kind is None:
                    if pScope.optedIn or hasLeanOptInAttr(dA):
                        infKind = inferDfnKind(
                            dfn,
                            child,
                            hasOl=hasOl,
                            informativeClasses=informativeClasses,
                            setFamilyForMap=setFamilyForMap,
                            unitForSet=unitForSet,
                            lookupTableRefs=lookupTableRefs,
                            sameParaDfns=dfns,
                        )
                effKind = dA.get("bs-lean-kind") or pScope.kind or infKind
                if fieldMem is None and effKind == "set" and "bs-lean-manual" not in dA:
                    famMem = _inferSetFamilyMemberOf(child, dfn, setFamilyForMap)
                _normalizeDfn(
                    doc,
                    dfn,
                    pScope,
                    inferredKind=infKind,
                    inferredFieldMemberOf=fieldMem,
                    inferredSetFamilyMemberOf=famMem,
                )
            continue

        if tag == "div" and child.hasAttr("data-algorithm"):
            divScope = scope.childFrom(child)
            divScope.insideAlgo = True
            if divScope.kind is None:
                infDivKind = inferContainerKind(child, informativeClasses)
                if infDivKind is not None:
                    divScope.kind = infDivKind
            # Inspect header `<p>`s to see whether this algorithm block has a defining `<dfn>`.
            headerDfns: list[t.ElementT] = []
            for sub in child.childElements():
                if sub.tag == "p" and not _isNonNormative(sub, informativeClasses):
                    headerDfns.extend(_collectNonIgnoredDfns(sub, informativeClasses))
                elif sub.tag in ("ol", "ul", "dl"):
                    break
            if (divScope.kind == "state-machine" or divScope.effect == "state-machine") and not divScope.stateType:
                algoBase = (
                    attrs.get("bs-lean-name")
                    or (_dfnLocalName(headerDfns[0], "state-machine", doc.md.leanNamespace) if headerDfns else None)
                    or deriveLeanName(child.get("data-algorithm") or child.get("id") or "machine", "algorithm")
                )
                divScope.stateType = f"{algoBase[0].upper()}{algoBase[1:]}State" if algoBase else "MachineState"
            if not headerDfns:
                _normalizeAnonymousAlgoDiv(doc, child, divScope)
                _walkScope(doc, child, divScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
            else:
                if len(headerDfns) == 1:
                    targetDfn = headerDfns[0]
                    targetAttrs = _leanAttrs(targetDfn)
                    for propAttr in _SINGLE_DFN_PROP_ATTRS:
                        if propAttr in attrs and propAttr not in targetAttrs:
                            targetDfn.set(propAttr, attrs[propAttr])
                _walkScope(doc, child, divScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
            continue

        if tag in ("table", "dl", "ul") and (scope.optedIn or hasLeanOptInAttr(attrs)):
            cScope = scope.childFrom(child)
            if not scope.inStateMachineDl and "bs-lean-kind" not in attrs:
                infCKind = inferContainerKind(child, informativeClasses)
                if infCKind is not None:
                    cScope.kind = infCKind
            if cScope.kind in ("enum", "struct") and "bs-lean-name" in attrs and not cScope.memberOf:
                cScope.memberOf = attrs["bs-lean-name"]
            if tag == "dl" and not scope.inStateMachineDl and (scope.kind == "state-machine" or scope.effect == "state-machine"):
                cScope.inStateMachineDl = True
            _walkScope(doc, child, cScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
            continue

        if tag == "dt" and scope.inStateMachineDl:
            dtScope = scope.childFrom(child)
            dtScope.inStateMachineDt = True
            _walkScope(doc, child, dtScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
            continue

        if tag == "dd" and scope.inStateMachineDl:
            ddScope = scope.childFrom(child)
            ddScope.inStateMachineDl = False
            ddScope.inStateMachineDt = False
            _walkScope(doc, child, ddScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
            continue

        if tag in _CONTAINER_SCOPING_TAGS or tag in ("main", "tbody", "thead", "tfoot", "td", "th", "span", "em", "strong", "code"):
            childScope = scope.childFrom(child)
            if tag in ("section", "div"):
                _checkScopedParamsAndType(child, attrs, childScope)
            _walkScope(doc, child, childScope, informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)


def processLean(doc: t.SpecT) -> None:
    """Validate `Lean-*` metadata / `lean-*` attributes and emit normalized public `data-lean-*` HTML."""
    _validateMetadata(doc)
    _emitHeadMeta(doc)
    if doc.body is None:
        return
    # Exclude `.theorem` (and custom `Theorem Class`) during Lean inference/walking
    # while leaving `doc.informativeClassSet` intact for normative link checks.
    theoremClass = doc.md.theoremClass or "theorem"
    theoremClasses = frozenset({"theorem", theoremClass})
    for el in doc.body.iterElements():
        _validateElementAttrs(el, theoremClasses)
    informativeClasses = doc.informativeClassSet | theoremClasses
    root = h.findFirstByTag(doc.body, "main") or doc.body
    structForMap: dict[str, str] = {}
    setFamilyForMap: dict[str, str] = {}
    unitForSet: set[str] = set()
    lookupTableRefs: set[str] = set()
    _collectLocalParents(doc, root, _LeanScope(), informativeClasses, structForMap, setFamilyForMap, unitForSet, lookupTableRefs)
    _walkScope(
        doc,
        root,
        _LeanScope(),
        informativeClasses,
        structForMap,
        setFamilyForMap,
        frozenset(unitForSet),
        frozenset(lookupTableRefs),
    )
