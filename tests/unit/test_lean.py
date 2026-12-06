from __future__ import annotations

from html.parser import HTMLParser
import io
import json
import os
import tempfile
import unittest

from bikeshed import InputSource, Spec, h, lean, retrieve
from bikeshed import messages as m
from bikeshed.metadata.parsers import LeanImport


def _buildSpec(
    body: str,
    extraMetadata: str = "",
    *,
    fileRequester: retrieve.DataFileRequester | None = None,
) -> tuple[Spec, list[str], str]:
    source = f"""<pre class='metadata'>
Title: Synthetic Lean Spec
Shortname: synth-lean
Status: DREAM
ED: https://example.com/synth-lean/
Editor: Test Author
Abstract: Synthetic specification for Bikeshed Lean syntax tests.
Boilerplate: omit feedback-header, omit generator, omit document-revision
Date: 1970-01-01
{extraMetadata}
</pre>

{body}
"""
    prevState = m.state
    buf = io.StringIO()
    m.state = m.MessagesState(silent=False, dieOn="nothing", printMode="plain", fh=buf)
    try:
        doc = Spec(
            inputSource=InputSource.StringInputSource(source, sourceName="<lean-unit-test>"),
            fileRequester=fileRequester or retrieve.DataFileRequester(fileType="readonly"),
            testing=True,
        )
        doc.preprocess()
        rendered = doc.serialize() or ""
        msgs = [line for line in buf.getvalue().splitlines() if line.strip()]
        return doc, msgs, rendered
    finally:
        m.state = prevState


class TestBikeshedLeanSupport(unittest.TestCase):
    def test_metadata_keys_and_head_meta_emission(self) -> None:
        doc, msgs, html = _buildSpec(
            "<h2 id='s1' lean-kind='set'>Tokens</h2>\n"
            "<p>A <dfn export>alpha token</dfn> is U+0041.</p>\n",
            extraMetadata=(
                "Lean-Namespace: Synth\n"
                "Lean-Import: UpstreamA https://example.test/upstream-a\n"
                "Lean-Import: UpstreamB https://example.test/upstream-b main\n"
                "Lean-Import: UpstreamC https://example.test/upstream-c v1 .\n"
                "Lean-Import: UpstreamD /local/repo dev pkg/lean\n"
            ),
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            self.assertEqual(doc.md.leanNamespace, "Synth")
            self.assertEqual(doc.md.leanRoot, "lean")
            self.assertEqual(
                doc.md.leanImports,
                [
                    LeanImport(module="UpstreamA", git="https://example.test/upstream-a", rev=None, subDir="lean"),
                    LeanImport(module="UpstreamB", git="https://example.test/upstream-b", rev="main", subDir="lean"),
                    LeanImport(module="UpstreamC", git="https://example.test/upstream-c", rev="v1", subDir=None),
                    LeanImport(module="UpstreamD", git="/local/repo", rev="dev", subDir="pkg/lean"),
                ],
            )
            self.assertIn('<meta content="Synth.Generated" name="lean-module">', html)
            self.assertIn('<meta content="Synth" name="lean-namespace">', html)
            self.assertIn('<meta content="lean" name="lean-root">', html)
            dfn = h.findFirstByTag(doc.body, "dfn")
            assert dfn is not None
            self.assertEqual(
                lean.extractDataLeanAttrs(dfn),
                {
                    "data-lean-kind": "set",
                    "data-lean-module": "Synth.Generated",
                    "data-lean-name": "Synth.isAlphaToken",
                },
            )
            self.assertIn('data-lean-name="Synth.isAlphaToken"', html)
            self.assertIn('data-lean-module="Synth.Generated"', html)
            self.assertIn('data-lean-kind="set"', html)
            self.assertNotIn("data-lean ", html)
            self.assertNotIn("data-lean>", html)
            self.assertIsNone(h.idMap(doc)["s1"].get("data-lean-kind"))
            self.assertEqual(h.idMap(doc)["s1"].get("bs-lean-kind"), "set")
        finally:
            doc.close()

        # Verify custom Lean-Root (relative dir and '.') emits matching `<meta name="lean-root">`.
        for customRoot in ("formal/lean", "."):
            docRoot, msgsRoot, htmlRoot = _buildSpec(
                "<p>Plain.</p>\n",
                extraMetadata=f"Lean-Namespace: Synth\nLean-Root: {customRoot}\n",
            )
            try:
                self.assertEqual([x for x in msgsRoot if "FATAL" in x or "ERROR" in x], [])
                self.assertEqual(docRoot.md.leanRoot, customRoot)
                self.assertIn(f'<meta content="{customRoot}" name="lean-root">', htmlRoot)
            finally:
                docRoot.close()

    def test_heading_and_section_scopes_with_ignore_override(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<h2 id='opted' lean lean-kind='set'>Opted In</h2>
<p>A <dfn export id='tok-a'>token a</dfn> is U+0061.</p>
<p lean-ignore>A <dfn export id='tok-ignored-p'>ignored para term</dfn> is skipped.</p>

<h3 id='sub-ignored' lean-ignore>Skipped Sub</h3>
<p>A <dfn export id='tok-sub-ignored'>sub ignored</dfn> is skipped.</p>

<h3 id='sub-active'>Active Sub</h3>
<p>A <dfn export id='tok-b' lean-name='customB'>token b</dfn> is U+0062.</p>

<h2 id='outside'>Outside</h2>
<p>A <dfn export id='tok-out'>outside term</dfn> is not opted in.</p>

<section lean lean-kind='const'>
  <p>The <dfn export id='const-k'>greeting label</dfn> is "<code>hi</code>".</p>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["tok-a"].get("data-lean-name"), "Synth.isTokenA")
            self.assertEqual(byId["tok-b"].get("data-lean-name"), "Synth.customB")
            self.assertEqual(byId["const-k"].get("data-lean-name"), "Synth.greetingLabel")
            self.assertEqual(byId["const-k"].get("data-lean-kind"), "const")
            self.assertIsNone(byId["tok-ignored-p"].get("data-lean-name"))
            self.assertIsNone(byId["tok-sub-ignored"].get("data-lean-name"))
            self.assertIsNone(byId["tok-out"].get("data-lean-name"))
        finally:
            doc.close()

    def test_multi_dfn_paragraph_and_lean_manual_verbatim(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<h2 id='prims' lean>Primitives</h2>
<p>A <dfn export id='p-atom' lean-kind='type' lean-manual='UInt8'>atom</dfn> has a
<dfn export id='p-atom-val' for='atom' lean-manual='UInt8.toNat'>value</dfn> and a
<dfn export id='p-ignored' lean-ignore>ignored note</dfn>.</p>
<p lean-name='outerName' lean-kind='predicate'>
  <dfn export id='d1' lean-name='firstPred'>first</dfn> and
  <dfn export id='d2' lean-manual='Bool'>second</dfn>.
</p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            # lean-manual targets stay internal (`bs-lean-manual`) and reflect verbatim in `data-lean-name`
            # (no Synth. prefix, no generated module, no `data-lean-manual` in HTML).
            self.assertIsNone(byId["p-atom"].get("data-lean-manual"))
            self.assertEqual(byId["p-atom"].get("bs-lean-manual"), "UInt8")
            self.assertEqual(byId["p-atom"].get("data-lean-name"), "UInt8")
            self.assertIsNone(byId["p-atom"].get("data-lean-module"))
            self.assertEqual(byId["p-atom-val"].get("data-lean-name"), "UInt8.toNat")
            self.assertIsNone(byId["p-ignored"].get("data-lean-name"))
            self.assertIsNone(byId["p-ignored"].get("data-lean-ignore"))
            self.assertEqual(byId["p-ignored"].get("bs-lean-ignore"), "")
            # Multi-dfn <p> must not clobber child attrs with parent lean-name.
            self.assertEqual(byId["d1"].get("data-lean-name"), "Synth.firstPred")
            self.assertEqual(byId["d2"].get("data-lean-name"), "Bool")
            self.assertIsNone(byId["d2"].get("data-lean-manual"))
            self.assertEqual(byId["d2"].get("bs-lean-manual"), "Bool")
        finally:
            doc.close()

    def test_param_dfn_wrapping_var_is_not_treated_as_separate_symbol(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<div algorithm='slice op' lean lean-name='sliceItems' lean-kind='algorithm'>
  <p>To <dfn export id='op-slice'>slice</dfn> <var>xs</var> with optional
  <dfn export for='op-slice' id='param-start'><var>start</var></dfn>:</p>
  <ol><li><p>Return <var>xs</var>.</p></li></ol>
</div>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["op-slice"].get("data-lean-name"), "Synth.sliceItems")
            self.assertIsNone(byId["param-start"].get("data-lean-name"))
        finally:
            doc.close()

    def test_enum_default_ctor_lower_camel_and_div_manual_propagation(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<table lean lean-kind='enum' lean-name='ErrKind'>
  <tr><td><dfn id='err-bad-token'>bad-token</dfn></td></tr>
  <tr><td><dfn id='err-custom' lean-ctor='myCustom'>other-token</dfn></td></tr>
</table>
<div algorithm='manual op' lean lean-manual='Synth.Manual.op'>
  <p>To <dfn id='op-manual'>run manual op</dfn>:</p>
  <ol><li><p>Do something.</p></li></ol>
</div>
<section lean lean-kind='type'>
  <p>A <dfn id='prim-num' lean-manual='Nat'>primitive number</dfn> is an integer.</p>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["err-bad-token"].get("data-lean-name"), "Synth.ErrKind.badToken")
            self.assertEqual(byId["err-custom"].get("data-lean-name"), "Synth.ErrKind.myCustom")
            self.assertIsNone(byId["op-manual"].get("data-lean-manual"))
            self.assertEqual(byId["op-manual"].get("bs-lean-manual"), "Synth.Manual.op")
            self.assertEqual(byId["op-manual"].get("data-lean-name"), "Synth.Manual.op")
            self.assertIsNone(byId["op-manual"].get("data-lean-module"))
            self.assertEqual(byId["prim-num"].get("data-lean-kind"), "type")
            self.assertEqual(byId["prim-num"].get("data-lean-name"), "Nat")
            self.assertIsNone(byId["prim-num"].get("data-lean-module"))
        finally:
            doc.close()

    def test_anonymous_algorithm_div(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<div id='setter-box' algorithm='update value' lean lean-name='setBoxValue' lean-ret='Box'>
  <p>To update a box with <var>v</var>:</p>
  <ol>
    <li><p>Return <var>v</var>.</p></li>
    <li lean-ignore><p>Sync auxiliary cache.</p></li>
  </ol>
</div>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            box = h.idMap(doc)["setter-box"]
            self.assertIsNone(box.get("data-lean"))
            self.assertEqual(box.get("bs-lean"), "")
            self.assertEqual(box.get("data-lean-kind"), "algorithm")
            self.assertEqual(box.get("data-lean-name"), "Synth.setBoxValue")
            self.assertEqual(box.get("data-lean-module"), "Synth.Generated")
            self.assertEqual(box.get("data-lean-ret"), "Box")
            self.assertNotIn("data-lean-ignore", html)
            lis = h.findByTag(box, "li")
            self.assertIsNone(lis[1].get("data-lean-ignore"))
            self.assertEqual(lis[1].get("bs-lean-ignore"), "")
        finally:
            doc.close()

    def test_validation_rejects_unknown_lean_attrs_and_invalid_values(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<p><dfn id='bad1' lean-nmae='typo'>bad typo</dfn></p>
<p><dfn id='bad2' data-lean-bogus='x'>bad data</dfn></p>
<p><dfn id='bad3' lean-kind='not-a-kind'>bad kind</dfn></p>
<p><dfn id='bad4' lean-effect='bogus-effect'>bad effect</dfn></p>
<p><dfn id='bad5' lean-manual='Nat' lean-ignore>conflict</dfn></p>
<p><dfn id='bad6' lean-name='123bad'>bad ident</dfn></p>
""",
            extraMetadata=(
                "Lean-Namespace: 123Bad\n"
                "Lean-Root: ../escape\n"
                "Lean-Import: BareOnly\n"
                "Lean-Import: Too Many Tokens Here Extra\n"
                "Lean-Import: 456Bad https://example.test/bad\n"
                "Lean-Import: GoodMod https://example.test/good main ../badsub\n"
            ),
        )
        try:
            joined = "\n".join(msgs)
            self.assertIn("Unknown Lean attribute 'lean-nmae'", joined)
            self.assertIn("Unknown Lean attribute 'data-lean-bogus'", joined)
            self.assertIn("Invalid lean-kind 'not-a-kind'", joined)
            self.assertIn("Invalid lean-effect 'bogus-effect'", joined)
            self.assertIn("cannot have both 'lean-manual' and 'lean-ignore'", joined)
            self.assertIn("expects a valid Lean identifier", joined)
            self.assertIn("Invalid Lean-Namespace identifier", joined)
            self.assertIn("Invalid Lean-Root path '../escape'", joined)
            self.assertIn("expects '<Namespace> <git-url> [<rev> [<subDir>]]' (2 to 4 tokens), got 'BareOnly'", joined)
            self.assertIn("expects '<Namespace> <git-url> [<rev> [<subDir>]]' (2 to 4 tokens), got 'Too Many Tokens Here Extra'", joined)
            self.assertIn("Invalid Lean-Import module identifier '456Bad'", joined)
            self.assertIn("Invalid Lean-Import subDir '../badsub'", joined)
        finally:
            doc.close()

    def test_value_type_and_heading_scoped_params(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<h2 id='atoms' lean lean-kind='set' lean-params='{C : Type} [CharLike C] (c : C)'>Atoms</h2>
<p>An <dfn export id='atom-t' lean-kind='type' lean-manual='Synth.Atom'>atom</dfn> is primitive.</p>
<p>A <dfn export id='atom-safe' lean-name='isSafeAtom' lean-value-type='Char'>safe atom</dfn> is not U+0000.</p>
<p>A <dfn export id='atom-str' lean-kind='predicate' lean-name='isSafeSeq' lean-params='(s : Seq)' lean-ret='Bool' lean-value-type='String'>safe seq</dfn> has safe atoms.</p>
<p><dfn id='bad-vt' lean-value-type=''>empty value type</dfn></p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            joined = "\n".join(msgs)
            self.assertIn("Attribute 'lean-value-type' expects a non-empty Lean type expression.", joined)
            byId = h.idMap(doc)
            # Manual type dfn does not inherit heading-scoped set params.
            self.assertIsNone(byId["atom-t"].get("data-lean-params"))
            # Set dfn inherits heading-scoped params and preserves lean-value-type.
            self.assertEqual(byId["atom-safe"].get("data-lean-kind"), "set")
            self.assertEqual(byId["atom-safe"].get("data-lean-params"), "{C : Type} [CharLike C] (c : C)")
            self.assertEqual(byId["atom-safe"].get("data-lean-value-type"), "Char")
            # Predicate dfn keeps its own params and preserves lean-value-type.
            self.assertEqual(byId["atom-str"].get("data-lean-params"), "(s : Seq)")
            self.assertEqual(byId["atom-str"].get("data-lean-value-type"), "String")
            self.assertIn('data-lean-value-type="Char"', html)
            self.assertIn('data-lean-value-type="String"', html)
        finally:
            doc.close()

    def test_refined_type_validation_and_emission(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<p>A <dfn export id='p-ref' lean lean-kind='predicate' lean-name='isSafeToken' lean-params='{S C : Type} [StringLike S C] [CharLike C] (s : S)' lean-ret='Bool' lean-refined-type='SafeToken'>safe token</dfn> is safe.</p>
<p><dfn id='bad-rt' lean-refined-type='123Bad'>bad refined type</dfn></p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            joined = "\n".join(msgs)
            self.assertIn("Attribute 'lean-refined-type' expects a valid Lean identifier", joined)
            byId = h.idMap(doc)
            self.assertEqual(byId["p-ref"].get("data-lean-refined-type"), "SafeToken")
            self.assertIn('data-lean-refined-type="SafeToken"', html)
        finally:
            doc.close()

    def test_state_machine_and_sum_dfn_normalization(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<p>A <dfn export id='toy-path' lean-kind='sum'>toy path</dfn> is either an
<dfn export id='toy-opaque-path' for='toy path'>opaque path</dfn> (a string) or a list of strings.</p>

<div algorithm='run machine' lean lean-kind='state-machine' lean-name='runMachine' lean-state-type='ToyState'>
  <p>To <dfn export id='op-machine'>run machine</dfn> <var>input</var>:</p>
  <ol>
    <li><p>Switch on <var>state</var>:</p>
      <dl>
        <dt><dfn id='st-init'>init state</dfn>
        <dd><ol><li><p>Terminate.</p></li></ol>
      </dl>
    </li>
  </ol>
</div>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["toy-path"].get("data-lean-kind"), "sum")
            self.assertEqual(byId["toy-path"].get("data-lean-name"), "Synth.ToyPath")
            self.assertEqual(byId["toy-opaque-path"].get("data-lean-kind"), "sum")
            self.assertEqual(byId["toy-opaque-path"].get("data-lean-member-of"), "ToyPath")
            self.assertEqual(byId["toy-opaque-path"].get("data-lean-ctor"), "opaque")
            self.assertEqual(byId["toy-opaque-path"].get("data-lean-name"), "Synth.ToyPath.opaque")
            self.assertEqual(byId["st-init"].get("data-lean-kind"), "enum")
            self.assertEqual(byId["st-init"].get("data-lean-member-of"), "ToyState")
            self.assertEqual(byId["st-init"].get("data-lean-ctor"), "init")
            self.assertEqual(byId["st-init"].get("data-lean-name"), "Synth.ToyState.init")
            self.assertIn('data-lean-name="Synth.ToyPath.opaque"', html)
            self.assertIn('data-lean-name="Synth.ToyState.init"', html)
            self.assertIn('data-lean-ctor="init"', html)
            self.assertNotIn("data-lean-state-type=", html)
            self.assertNotIn("style-invariant", html)
        finally:
            doc.close()

    def test_invariant_block_shorthand_metadata_and_assert_untouched(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<p class=invariant id='inv-html'>Every special record has a list payload.</p>

Invariant: No active record has a negative count.

<p>An inline <assert>normative assertion</assert> stays untouched.</p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            invClasses = byId["inv-html"].classes
            assert invClasses is not None
            self.assertIn("invariant", invClasses)
            self.assertIn("/* Boilerplate: style-invariant */", html)
            self.assertIn('<p class="invariant"><span class="marker">Invariant:</span> No active record has a negative count.</p>', html)
            self.assertIn('id="assert-', html)
        finally:
            doc.close()

    def test_invariant_class_metadata_override(self) -> None:
        doc, msgs, html = _buildSpec(
            """
Invariant: Custom class invariant holds.
""",
            extraMetadata="Invariant Class: custom-inv\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            self.assertIn('<p class="custom-inv"><span class="marker">Invariant:</span> Custom class invariant holds.</p>', html)
            self.assertIn("/* Boilerplate: style-invariant */", html)
        finally:
            doc.close()

    def test_theorem_block_shorthand_metadata_and_cleanup(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<section lean>
<h2>Theorem Parity</h2>

<p class=theorem id='thm-html' lean-name='roundtripThm'>Encoding then decoding returns the original bytes.</p>

<div class=theorem id='thm-div'>
  <p>Every valid input parses without error.</p>
</div>

<p>To <dfn export id='algo-with-thm'>compute tag</dfn> given <var>x</var>:</p>

Theorem: For every token, normalizing is idempotent.

<ol>
  <li><p>Return <var>x</var>.</p></li>
</ol>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            thmClasses = byId["thm-html"].classes
            assert thmClasses is not None
            self.assertIn("theorem", thmClasses)
            # Non-definition `.theorem` elements must not leak `data-lean-*` into published HTML.
            self.assertEqual(lean.extractDataLeanAttrs(byId["thm-html"]), {})
            self.assertNotIn("roundtripThm", html)
            # Intervening `Theorem:` between `<p>To <dfn>...</dfn>:</p>` and `<ol>` preserves algorithm inference.
            self.assertEqual(byId["algo-with-thm"].get("data-lean-kind"), "algorithm")
            self.assertEqual(byId["algo-with-thm"].get("data-lean-name"), "Synth.computeTag")
            self.assertIn("/* Boilerplate: style-theorem */", html)
            self.assertNotIn("/* Boilerplate: style-invariant */", html)
            self.assertIn(
                '<p class="theorem"><span class="marker">Theorem:</span> For every token, normalizing is idempotent.</p>',
                html,
            )
            # Verify `theorem` is not treated as an informative class in Bikeshed.
            self.assertNotIn("theorem", doc.md.informativeClasses)
            self.assertNotIn("theorem", doc.informativeClassSet)
            # Verify `theorem` is not prematurely added to VALID_LEAN_KINDS.
            self.assertNotIn("theorem", lean.VALID_LEAN_KINDS)
        finally:
            doc.close()

        # Verify `style-theorem` is omitted when the document contains no theorem blocks.
        docPlain, msgsPlain, htmlPlain = _buildSpec("<p>Plain paragraph.</p>\n")
        try:
            self.assertEqual([x for x in msgsPlain if "FATAL" in x or "ERROR" in x], [])
            self.assertNotIn("/* Boilerplate: style-theorem */", htmlPlain)
        finally:
            docPlain.close()

    def test_theorem_class_metadata_override(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<section lean>
<h2>Custom Theorem Class</h2>

<p>To <dfn export id='algo-custom-thm'>compute custom</dfn>:</p>

Theorem: Custom class theorem holds.

<ol>
  <li><p>Return true.</p></li>
</ol>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\nTheorem Class: custom-thm\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["algo-custom-thm"].get("data-lean-kind"), "algorithm")
            self.assertNotIn("custom-thm", doc.informativeClassSet)
            self.assertIn('<p class="custom-thm"><span class="marker">Theorem:</span> Custom class theorem holds.</p>', html)
            self.assertIn("/* Boilerplate: style-theorem */", html)
        finally:
            doc.close()

    def test_removed_attrs_rejected(self) -> None:
        doc, msgs, _ = _buildSpec(
            "<p>A <dfn lean-kind='type' lean-manual='String' lean-pred='X.isY'>bad</dfn>.</p>\n",
        )
        doc.close()
        self.assertTrue(any("Unknown Lean attribute 'lean-pred'" in x for x in msgs), msgs)

        doc2, msgs2, _ = _buildSpec(
            "<div algorithm='a' lean-name='f' lean-ret-wrap='X.mk'><p>Test</p></div>\n",
        )
        doc2.close()
        self.assertTrue(any("Unknown Lean attribute 'lean-ret-wrap'" in x for x in msgs2), msgs2)

        doc3, msgs3, _ = _buildSpec(
            "<div algorithm='a' lean-name='f'><ol><li lean-termination='var(x)'><p>Test</p></li></ol></div>\n",
        )
        doc3.close()
        self.assertTrue(any("Unknown Lean attribute 'lean-termination'" in x for x in msgs3), msgs3)

        doc4, msgs4, _ = _buildSpec(
            "<div algorithm='a' lean-name='f'><ol><li data-lean-termination='var(x)'><p>Test</p></li></ol></div>\n",
        )
        doc4.close()
        self.assertTrue(any("Unknown Lean attribute 'data-lean-termination'" in x for x in msgs4), msgs4)

        # All 20 Pass 14 + Pass 17 removed input attributes (and derived-only data-lean-{module,member-of,field}) are rejected
        # without leaking internal `bs-lean-*` names.
        removed_lean_attrs = [
            "lean-module",
            "lean-rank",
            "lean-state-var",
            "lean-state",
            "lean-default",
            "lean-field",
            "lean-member-of",
            "lean-alias-of",
            "lean-arg-order",
            "lean-key-col",
            "lean-val-col",
            "lean-key-dfn",
            "lean-val-dfn",
            "lean-key-type",
            "lean-val-type",
            "lean-measure-dfn",
            "lean-param",
            "lean-error-type",
            "lean-refined-base",
            "lean-env-type",
            "data-lean-env-type",
        ]
        body_removed = "\n".join(
            f"<p><dfn id='rem-{i}' {attr}='x'>rem {i}</dfn></p>" for i, attr in enumerate(removed_lean_attrs)
        ) + "\n" + "\n".join(
            f"<p><dfn id='der-{i}' {attr}='x'>der {i}</dfn></p>"
            for i, attr in enumerate(("data-lean-module", "data-lean-member-of", "data-lean-field"))
        )
        doc5, msgs5, _ = _buildSpec(body_removed)
        doc5.close()
        joined5 = "\n".join(msgs5)
        for attr in removed_lean_attrs:
            self.assertIn(f"Unknown Lean attribute '{attr}'", joined5)
        for attr in ("data-lean-module", "data-lean-member-of", "data-lean-field"):
            self.assertIn(f"Attribute '{attr}' is derived automatically", joined5)
        self.assertNotIn("bs-lean-", joined5)

    def test_optional_bare_lean_attr_on_all_constructs(self) -> None:
        doc, msgs, _html = _buildSpec(
            """
<h2 id='h-set' lean-kind='set'>Heading Set</h2>
<p>A <dfn export id='d-hset'>alpha rune</dfn> is U+0061.</p>

<h2 id='h-out'>Opted-Out Section</h2>
<p>A <dfn export id='d-direct' lean-kind='set'>beta rune</dfn> is U+0062.</p>
<p>A <dfn export id='d-manual' lean-manual='Nat'>manual nat</dfn> is an integer.</p>
<p lean-kind='const' lean-name='fromPara'>The <dfn export id='d-para'>para label</dfn> is "<code>ok</code>".</p>
<p>Plain prose with <var lean-type='Nat'>x</var> and <dfn id='d-param'><var lean-type='Nat'>y</var></dfn>.</p>
<p lean-ignore>Ignored <dfn export id='d-ign-p'>ignored para</dfn>.</p>
<p>Ignored <dfn export id='d-ign-d' lean-ignore>ignored dfn</dfn>.</p>

<div algorithm='named op' lean-name='namedOp'>
  <p>To <dfn export id='d-named-op'>run named</dfn>:</p>
  <ol><li><p>Return true.</p></li></ol>
</div>

<div id='anon-op' algorithm='anon op' lean-name='anonOp' lean-ret='Bool'>
  <p>To run anonymous:</p>
  <ol><li><p>Return true.</p></li></ol>
</div>

<section lean-kind='const'>
  <p>The <dfn export id='d-sec-const'>sec const</dfn> is 7.</p>
</section>

<table lean-kind='enum' lean-name='TblEnum'>
  <tr><td><dfn id='tbl-a'>first-item</dfn></td></tr>
</table>

<dl lean-kind='enum' lean-name='DlEnum'>
  <dt><dfn id='dl-a'>second-item</dfn></dt>
  <dd>Desc.</dd>
</dl>

<ul lean-kind='enum' lean-name='UlEnum'>
  <li><dfn id='ul-a'>third-item</dfn></li>
</ul>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["d-hset"].get("bs-lean"), "")
            self.assertIsNone(byId["d-hset"].get("data-lean"))
            self.assertEqual(byId["d-hset"].get("data-lean-name"), "Synth.isAlphaRune")
            self.assertEqual(byId["d-direct"].get("bs-lean"), "")
            self.assertEqual(byId["d-direct"].get("data-lean-name"), "Synth.isBetaRune")
            self.assertEqual(byId["d-manual"].get("bs-lean"), "")
            self.assertEqual(byId["d-manual"].get("bs-lean-manual"), "Nat")
            self.assertIsNone(byId["d-manual"].get("data-lean-manual"))
            self.assertEqual(byId["d-manual"].get("data-lean-name"), "Nat")
            self.assertEqual(byId["d-para"].get("bs-lean"), "")
            self.assertEqual(byId["d-para"].get("data-lean-name"), "Synth.fromPara")
            self.assertEqual(byId["d-named-op"].get("bs-lean"), "")
            self.assertEqual(byId["d-named-op"].get("data-lean-name"), "Synth.namedOp")
            self.assertEqual(byId["anon-op"].get("bs-lean"), "")
            self.assertEqual(byId["anon-op"].get("data-lean-name"), "Synth.anonOp")
            self.assertEqual(byId["d-sec-const"].get("bs-lean"), "")
            self.assertEqual(byId["d-sec-const"].get("data-lean-name"), "Synth.secConst")
            self.assertEqual(byId["tbl-a"].get("data-lean-name"), "Synth.TblEnum.firstItem")
            self.assertEqual(byId["dl-a"].get("data-lean-name"), "Synth.DlEnum.secondItem")
            self.assertEqual(byId["ul-a"].get("data-lean-name"), "Synth.UlEnum.thirdItem")
            self.assertEqual(byId["ul-a"].get("data-lean-member-of"), "UlEnum")
            # Negative cases: lean-ignore and <var lean-type=...> never opt in.
            self.assertIsNone(byId["d-param"].get("bs-lean"))
            self.assertIsNone(byId["d-param"].get("data-lean-name"))
            self.assertIsNone(byId["d-ign-p"].get("bs-lean"))
            self.assertIsNone(byId["d-ign-p"].get("data-lean-name"))
            self.assertIsNone(byId["d-ign-d"].get("bs-lean"))
            self.assertIsNone(byId["d-ign-d"].get("data-lean-name"))
        finally:
            doc.close()

    def test_public_vs_internal_html_reflection_boundaries(self) -> None:
        # Exercise ALL 15 PUBLIC_DATA_LEAN_ATTRS (12 author-input + 3 derived) and ALL 8 internal-only
        # authoring attributes and verify published HTML reflects ONLY the 15 public attrs on `<dfn>` / anonymous `<div algorithm>`.
        self.assertEqual(len(lean.PUBLIC_DATA_LEAN_ATTRS), 15)
        self.assertEqual(len(lean.VALID_BS_LEAN_ATTRS), 20)
        self.assertEqual(len(lean.DERIVED_DATA_LEAN_ATTRS), 3)
        self.assertIn("bs-lean-signature", lean.VALID_BS_LEAN_ATTRS)
        self.assertNotIn("data-lean-signature", lean.PUBLIC_DATA_LEAN_ATTRS)

        doc, msgs, html = _buildSpec(
            """
<section data-lean-kind='set' lean-type='Char'>
  <h2 id='h-sec' lean-params='{C : Type} [CharLike C] (c : C)'>Scoped Sets</h2>
  <p>A <dfn export id='d-set' lean-value-type='Char' lean-elem-fn='checkElem' lean-list-helper='checkList'>magic char</dfn> is U+0061.</p>
</section>

<p>A <dfn export id='d-fam' lean-kind='set-family' lean-name='TokenSet'>token set</dfn> is a set of chars.</p>
<p>The <dfn export id='d-fam-mem' lean-kind='set' lean-name='inAlphaSet' lean-ctor='alpha'>alpha token set</dfn> is a <a>token set</a> consisting of U+0061.</p>

<p>A <dfn export id='d-ref' lean-kind='predicate' lean-name='isSafeTok' lean-params='(s : String)' lean-context-params='(ctx : Ctx)' lean-ret='Bool' lean-refined-type='SafeTok' lean-deriving='DecidableEq, Repr'>safe tok</dfn> is safe.</p>

<p>A <dfn export id='d-struct' lean-kind='struct' lean-name='BoxRec'>box rec</dfn> is a struct.</p>
<p>A <a>box rec</a>'s <dfn export id='d-field' for='box rec' lean-type='String'>label</dfn> is a string, initially empty.</p>
<p lean-ignore>A <a>box rec</a> also has an associated <dfn export id='d-field-ign' for='box rec'>scratch</dfn>.</p>
<p>To <dfn export id='d-method' for='box rec'>reset box</dfn> is ignored outside opted-in scope.</p>

<p>A <dfn export id='d-man-ctor' lean-kind='const' lean-ctor='done' lean-manual='Synth.Res.done'>done</dfn> result.</p>

<table id='t-enum' lean-kind='enum' lean-name='ToyColor' lean-spec-name-fn='colorStr' lean-deriving='DecidableEq'>
  <tr><td><dfn id='c-red' lean-ctor='red'>red</dfn></td></tr>
</table>

<div id='div-named' algorithm='named algo' data-lean-name='namedAlgo' lean-kind='algorithm' lean-effect='except' lean-params='(x : Nat)' lean-ret='Nat' lean-injectable='#d-set:pred:Char->Bool'>
  <p>To <dfn export id='d-algo'>run named</dfn> <var lean-type='Int'>x</var>:</p>
  <ol>
    <li lean-ignore><p>Ignored step.</p></li>
    <li><p>Return <var>x</var>.</p></li>
  </ol>
</div>

<div id='div-sm' algorithm='machine' lean-kind='state-machine' lean-state-type='ToySt'>
  <p>To <dfn export id='d-sm' lean-manual='Synth.Manual.runSm'>run sm</dfn>:</p>
  <dl>
    <dt><dfn id='d-st'>start state</dfn></dt>
    <dd><ol><li><p>Done.</p></li></ol></dd>
  </dl>
</div>

<div id='div-anon' algorithm='anon algo' lean-name='anonOp' lean-effect='option' lean-ret='Nat'>
  <p>Run anonymous:</p>
  <ol><li><p>Return 0.</p></li></ol>
</div>

<p data-lean-ignore>Explicit data-lean-ignore paragraph.</p>
<p data-lean data-lean-manual='Nat'>Explicit internal data-lean attrs on <dfn id='d-exp-man'>exp man</dfn>.</p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])

            seenPublicAttrs: set[str] = set()
            leaks: list[str] = []

            class _Scanner(HTMLParser):
                def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
                    ad = dict(attrs)
                    leanKeys = [k for k in ad if k == "data-lean" or k.startswith("data-lean-") or k == "lean" or k.startswith("lean-") or k.startswith("bs-lean")]
                    if not leanKeys:
                        return
                    isAnonAlgo = tag == "div" and "data-algorithm" in ad and ad.get("id") == "div-anon"
                    if tag != "dfn" and not isAnonAlgo:
                        leaks.append(f"non-dfn <{tag} id={ad.get('id')!r}>: {leanKeys}")
                    for k in leanKeys:
                        if k not in lean.PUBLIC_DATA_LEAN_ATTRS:
                            leaks.append(f"non-public attr {k!r} on <{tag} id={ad.get('id')!r}>")
                        else:
                            seenPublicAttrs.add(k)

            _Scanner().feed(html)
            self.assertEqual(leaks, [], f"Leaked internal/non-dfn attrs in HTML:\n" + "\n".join(leaks))
            self.assertEqual(
                seenPublicAttrs,
                lean.PUBLIC_DATA_LEAN_ATTRS,
                f"Missing reflected public attrs: {lean.PUBLIC_DATA_LEAN_ATTRS - seenPublicAttrs}",
            )

            # Verify derived `data-lean-field`, `data-lean-member-of`, `data-lean-module`, and in-memory `bs-lean*`.
            byId = h.idMap(doc)
            self.assertEqual(byId["d-field"].get("data-lean-field"), "label")
            self.assertEqual(byId["d-field"].get("data-lean-member-of"), "BoxRec")
            self.assertEqual(byId["d-field"].get("data-lean-name"), "Synth.BoxRec.label")
            self.assertEqual(byId["d-field"].get("data-lean-module"), "Synth.Generated")
            self.assertIsNone(byId["d-field-ign"].get("data-lean-field"))
            self.assertIsNone(byId["d-method"].get("data-lean-field"))
            self.assertEqual(byId["d-fam-mem"].get("data-lean-member-of"), "TokenSet")
            self.assertEqual(byId["d-man-ctor"].get("data-lean-member-of"), "Res")
            self.assertIsNone(byId["d-man-ctor"].get("data-lean-module"))
            self.assertEqual(byId["div-sm"].get("bs-lean-state-type"), "ToySt")
            self.assertEqual(byId["d-algo"].get("data-lean-effect"), "except")
            self.assertEqual(byId["d-algo"].get("data-lean-name"), "Synth.namedAlgo")
            self.assertIsNone(byId["d-sm"].get("data-lean-module"))
            self.assertEqual(byId["d-st"].get("data-lean-ctor"), "start")
            self.assertEqual(byId["d-st"].get("data-lean-member-of"), "ToySt")
            self.assertEqual(byId["d-st"].get("data-lean-kind"), "enum")
            self.assertEqual(byId["d-st"].get("data-lean-name"), "Synth.ToySt.start")
            self.assertEqual(byId["d-exp-man"].get("data-lean-name"), "Nat")
            self.assertEqual(byId["d-exp-man"].get("bs-lean-manual"), "Nat")
            self.assertEqual(lean.extractDataLeanAttrs(byId["t-enum"]), {})
            self.assertEqual(lean.extractDataLeanAttrs(byId["div-named"]), {})
        finally:
            doc.close()

    def test_heading_dfn_and_struct_dl_reflection(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<h2 id='h-scope' lean>Container Heading</h2>
<h3 id='h-const' dfn export lean-kind='const' lean-manual='Synth.Tag.alpha' lean-type='Tag'>Alpha tag</h3>
<h4 id='h-algo' dfn algorithm export lean-name='decodeStep' lean-state-type='StepState' lean-params='(s : StepState)' lean-ret='Nat'>Decode step</h4>

<dl id='dl-state' lean-kind='struct' lean-name='StepState'>
  <dt><dfn id='f-acc'>step accum</dfn></dt>
  <dt><dfn id='f-cnt'>step count</dfn></dt>
  <dd>Each a number, initially 0.</dd>
  <dt><dfn id='f-lo'>step lower</dfn></dt>
  <dd>A byte, initially 0x80.</dd>
</dl>

<p>Unopted sibling paragraph outside heading dfn.</p>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)

            # Non-dfn container heading stays stripped in published HTML; heading-hosted `<hN dfn>` reflects public attrs only.
            self.assertEqual(lean.extractDataLeanAttrs(byId["h-scope"]), {})
            self.assertEqual(
                lean.extractDataLeanAttrs(byId["h-const"]),
                {
                    "data-lean-kind": "const",
                    "data-lean-name": "Synth.Tag.alpha",
                    "data-lean-type": "Tag",
                },
            )
            self.assertEqual(
                lean.extractDataLeanAttrs(byId["h-algo"]),
                {
                    "data-lean-kind": "algorithm",
                    "data-lean-module": "Synth.Generated",
                    "data-lean-name": "Synth.decodeStep",
                    "data-lean-params": "(s : StepState)",
                    "data-lean-ret": "Nat",
                },
            )
            self.assertIsNone(byId["h-algo"].get("data-lean-state-type"))
            self.assertEqual(byId["h-algo"].get("bs-lean-state-type"), "StepState")

            # `<dl lean-kind="struct">` strips attrs from `<dl>` and auto-derives `data-lean-field` + `data-lean-member-of` on field `<dfn>`s.
            self.assertEqual(lean.extractDataLeanAttrs(byId["dl-state"]), {})
            self.assertEqual(
                lean.extractDataLeanAttrs(byId["f-acc"]),
                {
                    "data-lean-field": "stepAccum",
                    "data-lean-member-of": "StepState",
                    "data-lean-module": "Synth.Generated",
                    "data-lean-name": "Synth.StepState.stepAccum",
                },
            )
            self.assertEqual(byId["f-cnt"].get("data-lean-field"), "stepCount")
            self.assertEqual(byId["f-lo"].get("data-lean-field"), "stepLower")
            self.assertIsNone(byId["f-acc"].get("data-lean-kind"))

            # Verify serialized HTML contains no leaked non-public or non-dfn attrs.
            leaks: list[str] = []

            class _HeadingScanner(HTMLParser):
                def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
                    ad = dict(attrs)
                    leanKeys = [k for k in ad if k == "data-lean" or k.startswith("data-lean-") or k == "lean" or k.startswith("lean-") or k.startswith("bs-lean")]
                    if not leanKeys:
                        return
                    isDfnHost = tag == "dfn" or (tag in ("h2", "h3", "h4", "h5", "h6") and "data-dfn-type" in ad)
                    if not isDfnHost:
                        leaks.append(f"non-dfn <{tag} id={ad.get('id')!r}>: {leanKeys}")
                    for k in leanKeys:
                        if k not in lean.PUBLIC_DATA_LEAN_ATTRS:
                            leaks.append(f"non-public attr {k!r} on <{tag} id={ad.get('id')!r}>")

            _HeadingScanner().feed(html)
            self.assertEqual(leaks, [], f"Leaked attrs in heading/struct HTML:\n" + "\n".join(leaks))
        finally:
            doc.close()

    def test_tier2_inferred_kind_and_refined_value_type(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<section lean>
<h2>Tier 2 Kind and Value-Type Inference</h2>

<p>A <dfn export id='t-box' lean-name='BoxRec'>box rec</dfn> is a struct with fields.</p>
<p>A <a href='#t-box'>box rec</a>'s <dfn export for='box rec' id='f-tag'>tag</dfn> is a string.</p>
<p>A <a href='#t-box'>box rec</a>'s <dfn export for='box rec' id='op-size' lean-name='boxSize' lean-ret='Nat'>size</dfn> is the count of entries.</p>

<p>A <dfn export id='t-route' lean-name='DocRoute'>doc route</dfn> is either an
<dfn export for='doc route' id='t-route-raw'>raw route</dfn> (a string) or a list of strings.</p>

<p>A <dfn export id='t-tag-key'>special tag</dfn> is listed in column 1 with its
<dfn export id='t-tag-val'>tag weight</dfn> in column 2:</p>
<table>
  <tr><th><a href='#t-tag-key'>special tag</a></th><th><a href='#t-tag-val'>tag weight</a></th></tr>
  <tr><td>"alpha"</td><td>1</td></tr>
</table>

<p>A <dfn export id='t-fam' lean-name='MaskSet'>mask set</dfn> is one of:</p>
<p>The <dfn export id='t-set-mem' lean-ctor='ctrl' lean-name='inCtrlMask'>ctrl mask</dfn> is a
<a href='#t-fam'>mask set</a> consisting of U+0000.</p>
<p>A <dfn export id='t-set-plain'>digit glyph</dfn> is a code point in the range U+0030 (0) to U+0039 (9), inclusive.</p>

<p>The <dfn export id='t-const'>default tag</dfn> is "<code>alpha</code>".</p>

<p>A <a href='#t-box'>box rec</a> <dfn export id='t-pred'>is active</dfn> if its <a href='#f-tag'>tag</a> is non-empty.
A <a href='#t-box'>box rec</a> <dfn export id='t-alias-neg'>is not active</dfn> if it is not <a href='#t-pred'>is active</a>.</p>
<p><dfn export id='t-alias-syn'>is enabled</dfn> is a synonym for <a href='#t-pred'>is active</a>.</p>
<p>A <var>a</var> is a <dfn export id='t-pred-conv'>sub item</dfn> of <var>b</var>
(and conversely, <var>b</var> is a <dfn export id='t-alias-conv'>sup item</dfn> of <var>a</var>) if true.</p>

<p>A <dfn export id='t-unit-esc'>escaped glyph</dfn> is U+0025 (%) followed by two <a href='#t-set-plain'>digit glyph</a>s.</p>
<p>A <dfn export id='t-unit-comp'>token glyph</dfn> is a <a href='#t-set-plain'>digit glyph</a> or a <a href='#t-unit-esc'>escaped glyph</a>.</p>

<table lean-name='ErrCode'>
  <tr><td><dfn id='t-enum-tbl'>bad-tag</dfn></td></tr>
</table>

<dl lean-name='StepState'>
  <dt><dfn id='t-dl-field'>step accum</dfn></dt>
  <dd>A number, initially 0.</dd>
</dl>

<div algorithm lean-name='runSM' lean-state-type='RunState'>
  <p>The <dfn export id='t-sm'>runner</dfn> takes <var>input</var>:</p>
  <ol>
    <li>Switch on <var>state</var>:
      <dl class='switch'>
        <dt><dfn id='t-sm-st'>init state</dfn></dt>
        <dd><ol><li>Terminate.</li></ol></dd>
      </dl>
    </li>
  </ol>
</div>

<div algorithm lean-name='doWork'>
  <p>To <dfn export id='t-algo-div'>do work</dfn> given <var>x</var>:</p>
  <ol><li>Return <var>x</var>.</li></ol>
</div>

<p>A <dfn export id='t-ref-default' lean-name='isSafeTok' lean-refined-type='SafeTok'>safe tok</dfn> is a string.</p>
<p>A <dfn export id='t-ref-override' lean-name='isCustomTok' lean-refined-type='CustomTok' lean-value-type='String'>custom tok</dfn> is a string.</p>
<p>The <dfn export id='t-kind-override' lean-kind='predicate'>override me</dfn> is "<code>alpha</code>".</p>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["t-box"].get("data-lean-kind"), "struct")
            self.assertEqual(byId["f-tag"].get("data-lean-field"), "tag")
            self.assertEqual(byId["f-tag"].get("data-lean-member-of"), "BoxRec")
            self.assertIsNone(byId["f-tag"].get("data-lean-kind"))
            self.assertEqual(byId["op-size"].get("data-lean-kind"), "algorithm")

            self.assertEqual(byId["t-route"].get("data-lean-kind"), "sum")
            self.assertEqual(byId["t-route-raw"].get("data-lean-kind"), "sum")
            self.assertEqual(byId["t-route-raw"].get("data-lean-member-of"), "DocRoute")
            self.assertEqual(byId["t-route-raw"].get("data-lean-ctor"), "raw")

            self.assertEqual(byId["t-tag-key"].get("data-lean-kind"), "lookup-table")
            self.assertEqual(byId["t-tag-val"].get("data-lean-kind"), "lookup-table")

            self.assertEqual(byId["t-fam"].get("data-lean-kind"), "set-family")
            # Set-family member with explicit lean-ctor stays kind="set" (not "enum")!
            self.assertEqual(byId["t-set-mem"].get("data-lean-kind"), "set")
            self.assertEqual(byId["t-set-mem"].get("data-lean-member-of"), "MaskSet")
            self.assertEqual(byId["t-set-mem"].get("data-lean-ctor"), "ctrl")
            self.assertEqual(byId["t-set-plain"].get("data-lean-kind"), "set")

            self.assertEqual(byId["t-const"].get("data-lean-kind"), "const")
            self.assertEqual(byId["t-pred"].get("data-lean-kind"), "predicate")
            self.assertEqual(byId["t-alias-neg"].get("data-lean-kind"), "alias")
            self.assertEqual(byId["t-alias-syn"].get("data-lean-kind"), "alias")
            self.assertEqual(byId["t-pred-conv"].get("data-lean-kind"), "predicate")
            self.assertEqual(byId["t-alias-conv"].get("data-lean-kind"), "alias")

            self.assertEqual(byId["t-unit-esc"].get("data-lean-kind"), "unit")
            self.assertEqual(byId["t-unit-comp"].get("data-lean-kind"), "unit")

            self.assertEqual(byId["t-enum-tbl"].get("data-lean-kind"), "enum")
            self.assertEqual(byId["t-enum-tbl"].get("data-lean-member-of"), "ErrCode")

            self.assertEqual(byId["t-dl-field"].get("data-lean-field"), "stepAccum")
            self.assertEqual(byId["t-dl-field"].get("data-lean-member-of"), "StepState")
            self.assertIsNone(byId["t-dl-field"].get("data-lean-kind"))

            self.assertEqual(byId["t-sm"].get("data-lean-kind"), "state-machine")
            self.assertEqual(byId["t-sm-st"].get("data-lean-kind"), "enum")
            self.assertEqual(byId["t-sm-st"].get("data-lean-member-of"), "RunState")
            self.assertEqual(byId["t-algo-div"].get("data-lean-kind"), "algorithm")

            # `lean-refined-type` defaults `data-lean-value-type` unless explicitly overridden.
            self.assertEqual(byId["t-ref-default"].get("data-lean-value-type"), "Synth.SafeTok")
            self.assertEqual(byId["t-ref-override"].get("data-lean-value-type"), "String")
            self.assertIn('data-lean-value-type="Synth.SafeTok"', html)

            # Explicit `lean-kind` always overrides inference.
            self.assertEqual(byId["t-kind-override"].get("data-lean-kind"), "predicate")
        finally:
            doc.close()

    def test_theorem_lean_signature_validation_and_zero_html_leakage(self) -> None:
        doc, msgs, html = _buildSpec(
            """
<section lean>
<h2>Theorem Signatures</h2>
<p>The <dfn export id='c-tag'>default tag</dfn> is "<code>ok</code>".</p>

<p class=theorem id='thm-p' lean lean-name='tag_nonempty' lean-signature='defaultTag ≠ ""'>
The [=default tag=] is non-empty.
</p>

<div class=theorem id='thm-div' lean>
  <p>Key properties:</p>
  <ul>
    <li id='thm-li-1' lean-name='prime_id' lean-signature="(x' : Nat) : x' = x'">Identity with prime binder.</li>
    <li id='thm-li-2' lean-name='char_lit' lean-signature="(cs : List Char) : cs.head? ≠ some '\\uFEFF' → cs ≠ ['\\uFEFF']">Char literal escapes.</li>
  </ul>
</div>

<p class=theorem id='thm-spans' lean>
  <span id='thm-sp-1' lean-name='sp_one' lean-signature='(n : Nat) : n = n'>Reflexivity</span> and
  <span id='thm-sp-2' data-lean-name='sp_two' lean-signature='(s : String) : s = ":=" → s ≠ ""'>string literal</span>.
</p>
</section>
""",
            extraMetadata="Lean-Namespace: Synth\n",
        )
        try:
            self.assertEqual([x for x in msgs if "FATAL" in x or "ERROR" in x], [])
            byId = h.idMap(doc)
            self.assertEqual(byId["thm-p"].get("bs-lean-name"), "tag_nonempty")
            self.assertEqual(byId["thm-p"].get("bs-lean-signature"), 'defaultTag ≠ ""')
            self.assertEqual(byId["thm-li-1"].get("bs-lean-name"), "prime_id")
            self.assertEqual(byId["thm-li-1"].get("bs-lean-signature"), "(x' : Nat) : x' = x'")
            self.assertEqual(byId["thm-sp-1"].get("bs-lean-name"), "sp_one")
            self.assertEqual(byId["thm-sp-2"].get("bs-lean-name"), "sp_two")

            for elId in ("thm-p", "thm-div", "thm-li-1", "thm-li-2", "thm-spans", "thm-sp-1", "thm-sp-2"):
                self.assertEqual(lean.extractDataLeanAttrs(byId[elId]), {}, f"Leaked data-lean on #{elId}")

            leaks: list[str] = []

            class _ThmScanner(HTMLParser):
                def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
                    ad = dict(attrs)
                    leanKeys = [
                        k
                        for k in ad
                        if k in ("data-lean", "bs-lean", "lean")
                        or k.startswith(("data-lean-", "bs-lean-", "lean-"))
                    ]
                    if leanKeys and tag != "dfn":
                        leaks.append(f"<{tag} id={ad.get('id')!r}>: {leanKeys}")

            _ThmScanner().feed(html)
            self.assertEqual(leaks, [], f"Leaked Lean attrs on theorem elements:\n" + "\n".join(leaks))
            for secret in ("tag_nonempty", "prime_id", "char_lit", "sp_one", "sp_two", "lean-signature"):
                self.assertNotIn(secret, html)
        finally:
            doc.close()

        # Custom `Theorem Class:` accepts `lean-signature`.
        docCustom, msgsCustom, htmlCustom = _buildSpec(
            """
<p class=custom-thm id='cthm' lean-name='ok_thm' lean-signature='True'>Custom theorem class.</p>
""",
            extraMetadata="Lean-Namespace: Synth\nTheorem Class: custom-thm\n",
        )
        try:
            self.assertEqual([x for x in msgsCustom if "FATAL" in x or "ERROR" in x], [])
            self.assertEqual(h.idMap(docCustom)["cthm"].get("bs-lean-signature"), "True")
            self.assertNotIn("ok_thm", htmlCustom)
        finally:
            docCustom.close()

        # Negative validation checks for `lean-signature`.
        badCases = [
            ("<p lean-name='bad' lean-signature='True'>Not a theorem.</p>", "only allowed on theorem"),
            ("<p class=theorem lean-name='bad' lean-signature='   '>Empty sig.</p>", "non-empty"),
            ("<p class=theorem lean-name='bad' lean-signature='(x : Nat : x = x'>Unbalanced.</p>", "unbalanced"),
            ("<p class=theorem lean-name='bad' lean-signature='(x : Nat) : x = x := rfl'>Has assign.</p>", "':=' or 'sorry'"),
            ("<p class=theorem lean-name='bad' lean-signature='(x : Nat) : sorry'>Has sorry.</p>", "':=' or 'sorry'"),
            ('<p class=theorem lean-name="bad" lean-signature=\'(s : String) : s = "unterminated\'>Unterm.</p>', "unterminated"),
        ]
        for body, expectedSubstr in badCases:
            dBad, mBad, _ = _buildSpec(body, extraMetadata="Lean-Namespace: Synth\n")
            try:
                joined = "\n".join(mBad)
                self.assertIn(expectedSubstr, joined, f"Expected {expectedSubstr!r} for {body!r}, got: {joined}")
            finally:
                dBad.close()

    def test_scoped_params_and_type_require_lean_kind_and_authored_error_spelling(self) -> None:
        # Scoped `lean-params` / `lean-type` on a heading or `<section>` without an active `lean-kind` is diagnosed.
        for body, expected in [
            ("<h2 lean-params='(c : Char)'>Bad Heading</h2>", "Scoped 'lean-params' on <h2> requires an active 'lean-kind'"),
            ("<section lean-type='Char'><p>Body.</p></section>", "Scoped 'lean-type' on <section> requires an active 'lean-kind'"),
            ("<div data-lean-params='(c : Char)'><p>Body.</p></div>", "Scoped 'data-lean-params' on <div> requires an active 'lean-kind'"),
            ("<p><dfn data-lean-value-type=''>empty</dfn></p>", "Attribute 'data-lean-value-type' expects a non-empty Lean type expression."),
            ("<p><dfn lean-name='bad name'>bad</dfn></p>", "Attribute 'lean-name' expects a valid Lean identifier"),
        ]:
            dBad, mBad, _ = _buildSpec(body, extraMetadata="Lean-Namespace: Synth\n")
            try:
                joined = "\n".join(mBad)
                self.assertIn(expected, joined, f"Expected {expected!r} for {body!r}, got: {joined}")
            finally:
                dBad.close()


if __name__ == "__main__":
    unittest.main()
