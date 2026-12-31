# Convex quartic forms in at most nine variables are sums of squares

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 31 December 2026

**Theorem.** Every convex quartic form in n ≤ 9 real variables is a sum of squares of quadratic forms. Consequently, a convex quartic form in any number of variables becomes a sum of squares when restricted to a subspace of dimension at most nine.

Let n₄ be the smallest number of variables in which some convex quartic form is not a sum of squares. The theorem gives n₄ ≥ 10. With the 60-variable example published by TheNitromeFan [5],

**10 ≤ n₄ ≤ 60.**

The number n₄ is a true threshold. If f(x) is convex and not a sum of squares, then f(x) + t⁴ has the same two properties in one more variable, so such forms exist in every number of variables from n₄ on. Convexity is essential, because in four variables there are nonnegative quartic forms that are not sums of squares [6].

## Status of the proof

| Variables | Verification |
|---|---|
| n ≤ 6 | Proved in Lean 4 and checked again with the independent kernel Nanoda. It also passed a separate internal audit, carried out with a different AI model from the one that produced it. The case n ≤ 5 is public [4]. |
| 7 ≤ n ≤ 9 | Written proof with exact integer certificates. Both passed a separate internal audit, carried out with a different AI model from the one that produced them. This range is not formalized in Lean. |

The upper bound 60 rests on the exact computer-assisted certificates in [5].

## Background

Parrilo asked in 2007 whether every convex form is a sum of squares. Blekherman [2] proved that in each fixed even degree at least four, convex forms that are not sums of squares exist once the number of variables is large. Saunderson [3] gave an explicit example, a quartic in 272 variables. In the other direction, El Khadir [1] proved that convex quartic forms in four variables are sums of squares, and [4] settled five variables.

## Commitment

Two archives are fixed separately and are not yet public: the Lean 4 and Nanoda package for n ≤ 6, and the written proof, integer certificates and verification program for 7 ≤ n ≤ 9. Each digest below is the SHA-256 hash of a distinct 32-byte secret random prefix followed by the bytes of that archive, so either archive can be released and verified independently as unchanged since this announcement.

- n ≤ 6 (Lean 4 and Nanoda archive): `216c5a309682c90c986fc4c85b8235c0b65ac287b0448d4a97b60e528e1f445e`
- 7 ≤ n ≤ 9 (written proof, integer certificates and verifier archive): `14d7794150cbacd1928d0d55e22e7eb6f0febf0ef92cedbc66152f9c0b8d70d2`

## References

1. B. El Khadir, *On Sum of Squares Representation of Convex Forms and Generalized Cauchy–Schwarz Inequalities*, [arXiv:1909.07546](https://arxiv.org/abs/1909.07546).
2. G. Blekherman, *Convex Forms that are not Sums of Squares*, [arXiv:0910.0656](https://arxiv.org/abs/0910.0656).
3. J. Saunderson, *A convex form that is not a sum of squares*, [arXiv:2105.08432](https://arxiv.org/abs/2105.08432).
4. K. Kim, *Sums of Squares for Convex Quinary Quartics and Ternary Octics*, v1.0.2, 30 December 2026, [doi:10.5281/zenodo.25673474](https://doi.org/10.5281/zenodo.25673474), [GitHub](https://github.com/karma012382/convex-forms-sos-54-38-lean4-v1).
5. TheNitromeFan, *convex-quartic-search*, 30 December 2026 (UTC), [GitHub](https://github.com/TheNitromeFan/convex-quartic-search), commit 5408b19.
6. D. Hilbert, *Über die Darstellung definiter Formen als Summe von Formenquadraten*, Math. Ann. 32 (1888), 342–350.

AI-assisted research disclosure. Large language models (Claude Opus, Gemini and GPT/Codex) were used in proof search, exact verification, Lean 4 formalization and drafting. I directed the research, reviewed all results, and take full responsibility for the content.
