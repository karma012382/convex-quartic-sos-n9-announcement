# Convex quartic forms in at most nine variables are sums of squares

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 31 December 2026

**Version 2.0.0 (Full Proof, Lean 4 Formalization, and Exact Integer Certificates).**  
This release opens the two sealed archives committed in v1.0.0 ([doi:10.5281/zenodo.25831666](https://doi.org/10.5281/zenodo.25831666)) together with both 32-byte commitment salts so that anyone can verify that both proofs and all certificates are byte-for-byte unchanged since the v1.0.0 announcement.

**Theorem.** Every convex quartic form in n ≤ 9 real variables is a sum of squares of quadratic forms. Consequently, a convex quartic form in any number of variables becomes a sum of squares when restricted to a subspace of dimension at most nine.

Let n₄ be the smallest number of variables in which some convex quartic form is not a sum of squares. The theorem gives n₄ ≥ 10. With the 60-variable example published by TheNitromeFan [5],

**10 ≤ n₄ ≤ 60.**

The number n₄ is a true threshold. If f(x) is convex and not a sum of squares, then f(x) + t⁴ has the same two properties in one more variable, so such forms exist in every number of variables from n₄ on. Convexity is essential, because in four variables there are nonnegative quartic forms that are not sums of squares [6].

## Verification summary & repository layout

| Variables | Verification | Location |
|---|---|---|
| **n ≤ 6** | **Lean 4.37.1 + Mathlib** (51 modules, standard 3 axioms only), rechecked with the independent kernel **Nanoda** (38,815 declarations) and internally audited with a separate AI model. The case n ≤ 5 is also available separately [4]. | [`n_le_6/`](n_le_6/) · [`archives/convex-quartic-six-lean4.zip`](archives/convex-quartic-six-lean4.zip) |
| **7 ≤ n ≤ 9** | **Written proof + exact integer certificates** (42,126 exact entries rebuilt from scratch in integer arithmetic, zero floating-point operations). Both the proof and certificates passed separate internal audits with independent AI models. Not formalized in Lean. | [`n_7_to_9/PROOF.md`](n_7_to_9/PROOF.md) · [`n_7_to_9/verify.py`](n_7_to_9/verify.py) · [`archives/convex9_bundle_v1.zip`](archives/convex9_bundle_v1.zip) |

## Quick independent verification

```bash
# 1. Verify that both released archives match the v1.0.0 salted SHA-256 commitments
python3 verify_commitments.py

# 2. Independently rebuild and check all 42,126 exact integer entries for n = 7, 8, 9 (~1 min, stdlib only)
python3 n_7_to_9/verify.py
python3 n_7_to_9/verify.py --force-fail   # negative control: must exit with code 1

# 3. Independently build and verify the n <= 6 Lean 4 proof (Lean v4.37.1 + Mathlib)
cd n_le_6 && lake build
```

See [`n_le_6/README.md`](n_le_6/README.md) for the exact theorem statement `S6.convex_quartic_sos` and Nanoda kernel verification commands, and [`n_7_to_9/PROOF.md`](n_7_to_9/PROOF.md) for the full self-contained written proof of n ≤ 9.

## Commitment opening (matching v1.0.0)

Both salted SHA-256 commitments published in v1.0.0 (`COMMITMENT_DUAL.json`, [doi:10.5281/zenodo.25831666](https://doi.org/10.5281/zenodo.25831666)) are opened in [`COMMITMENT_OPENING.json`](COMMITMENT_OPENING.json):

- **n ≤ 6** (`archives/convex-quartic-six-lean4.zip`): `216c5a309682c90c986fc4c85b8235c0b65ac287b0448d4a97b60e528e1f445e`
- **7 ≤ n ≤ 9** (`archives/convex9_bundle_v1.zip`): `14d7794150cbacd1928d0d55e22e7eb6f0febf0ef92cedbc66152f9c0b8d70d2`

## Background

Parrilo asked in 2007 whether every convex form is a sum of squares. Blekherman [2] proved that in each fixed even degree at least four, convex forms that are not sums of squares exist once the number of variables is large. Saunderson [3] gave an explicit example, a quartic in 272 variables. In the other direction, El Khadir [1] proved that convex quartic forms in four variables are sums of squares, and [4] settled five variables.

## References

1. B. El Khadir, *On Sum of Squares Representation of Convex Forms and Generalized Cauchy–Schwarz Inequalities*, [arXiv:1909.07546](https://arxiv.org/abs/1909.07546).
2. G. Blekherman, *Convex Forms that are not Sums of Squares*, [arXiv:0910.0656](https://arxiv.org/abs/0910.0656).
3. J. Saunderson, *A convex form that is not a sum of squares*, [arXiv:2105.08432](https://arxiv.org/abs/2105.08432).
4. K. Kim, *Sums of Squares for Convex Quinary Quartics and Ternary Octics*, v1.0.2, 30 December 2026, [doi:10.5281/zenodo.25673474](https://doi.org/10.5281/zenodo.25673474), [GitHub](https://github.com/karma012382/convex-forms-sos-54-38-lean4-v1).
5. TheNitromeFan, *convex-quartic-search*, 30 December 2026 (UTC), [GitHub](https://github.com/TheNitromeFan/convex-quartic-search), commit 5408b19.
6. D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32 (1888), 342–350.

AI-assisted research disclosure. Large language models (Claude Opus, Gemini and GPT/Codex) were used in proof search, exact verification, Lean 4 formalization and drafting. I directed the research, reviewed all results, and take full responsibility for the content.
