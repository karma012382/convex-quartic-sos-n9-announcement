# Convex quartic forms in at most six variables are sums of squares

**Every real quartic form in at most six variables that is convex on ℝⁿ is a sum of squares of real quadratic forms. The proof is formalized in Lean 4 with Mathlib.**

## Statement

```lean
theorem S6.convex_quartic_sos {n : ℕ} (hn : n ≤ 6) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x => MvPolynomial.eval x p) :
    (∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2) ∧ IsSumSq p
```

Polynomials, homogeneity, convexity and `IsSumSq` are the definitions of Mathlib. The equation `p = ∑ a, s a ^ 2` is an identity of polynomials.

| Theorem | Content |
|---|---|
| `S6.convex_quartic_sos` | the theorem above, `n ≤ 6` |
| `ConvexQuartic.convex_quartic_sub_sq_sos` | `n ≤ 5`: if `q` is a quadratic form with `q² ≤ p` pointwise, then `p − q²/295` is a sum of squares of quadratic forms |
| `ConvexQuartic.convex_quartic_sos`, `ConvexQuartic.convex_quartic_isSumSq` | `n ≤ 5`, without the subtracted square |
| `QuarticNormalization.general_convex_quartic_sos_of_normalized` | for every `N`: it is enough to treat positive definite tensors in `1 ≤ k ≤ N` variables with `∑ₖ T(eₖ,eₖ,eᵢ,eⱼ) = δᵢⱼ` |
| `S6.isSumSq_iff` | `IsSumSq p` holds exactly when `p` is a finite sum `∑ s a ^ 2` |
| `S6.hypotheses_satisfiable` | `(x₀² + ⋯ + x₅²)²` satisfies the hypotheses and is positive definite |
| `S6.convexity_needed` | `−x₀⁴` is a quartic form and is not a sum of squares |
| `S6.homogeneity_needed` | the constant `1` is convex and is not a sum of squares of quadratic forms |
| `S6.converse_fails` | `x₀²x₁²` is a square and is not convex |

## Known cases

| Variables | Result | Source |
|---|---|---|
| `n ≤ 4` | convex quartic forms are sums of squares | El Khadir (2019), [arXiv:1909.07546](https://arxiv.org/abs/1909.07546) |
| `n ≤ 5` | convex quartic forms are sums of squares | Kim (2026), [doi:10.5281/zenodo.25776629](https://doi.org/10.5281/zenodo.25776629) |
| `n ≤ 6` | convex quartic forms are sums of squares | this project |
| `n = 60` | a convex quartic form that is not a sum of squares is listed | [convex-quartic-search](https://github.com/TheNitromeFan/convex-quartic-search) (2026) |
| `n = 272` | an explicit convex quartic form that is not a sum of squares | Saunderson (2023), [doi:10.1287/moor.2022.1273](https://doi.org/10.1287/moor.2022.1273) |
| large `n` | convex forms that are not sums of squares exist | Blekherman (2009), [arXiv:0910.0656](https://arxiv.org/abs/0910.0656) |

## Outline of the proof

1. A convex quartic form corresponds to a symmetric tensor `T` with `T(x,x,y,y) ≥ 0`. If the form has a nontrivial zero, one variable can be removed. Otherwise a minimisation over matrices of determinant one gives coordinates in which `∑ₖ T(eₖ,eₖ,eᵢ,eⱼ) = δᵢⱼ`.
2. The cone of sums of squares of quadratic forms is closed. A tensor outside the cone is separated from it by a linear functional, and the functional has a positive semidefinite moment matrix.
3. In six variables, eleven quantities built from `T` and a symmetric matrix `H` are nonnegative. Nine of them are averages of `T(x,x,v(x),v(x))` over the sphere for a polynomial vector field `v`. The other two use `T(A,A) ≤ ‖A‖²`.
4. A combination of the eleven quantities with positive integer weights leaves two of the twelve invariants that occur. This gives a positive multiple of `T(y,y,y,y) − r‖y‖⁴` with `r > 1/100` as a sum of squares.
5. The sphere averages are evaluated by a finite positive quadrature rule and by integration by parts, with rational coefficients.

## Modules

| Module (`ConvexQuarticSix/`) | Content |
|---|---|
| `FiveVariables`, `Normalization` | tensors, normalisation, the cases `n ≤ 5`, reduction in every dimension |
| `Separation`, `MomentMatrix`, `PairForm` | closed cone, separating functional, moment matrix |
| `GaussianGrid`, `SphereMoment`, `Polarization`, `PolarRule`, `SphereParts`, `Moments1`–`Moments8` | quadrature and sphere moments |
| `IntegerRows`, `Tests`, `QuadraticLift`, `TestLift`, `Reduction` | the eleven quantities and the reduction to one scalar identity |
| `Contraction`, `Diagrams`, `Petals`, `SphereTest`, `Entry`, `RowContract` | contractions and their values |
| `SphereEntries0`–`SphereEntries12`, `MatrixS`, `UpperPair`, `UpperSlots`, `UpperEntries`, `MatrixU`, `MatrixV` | matrix entries |
| `Main`, `Checks` | the theorem, and the last five rows of the first table |

## Checking the proof

The project uses Lean 4.37.1 and Mathlib v4.37.1 (commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). [elan](https://github.com/leanprover/elan) selects the toolchain from `lean-toolchain`.

```
lake exe cache get                      # prebuilt Mathlib files
lake build
lake env lean CheckAxioms.lean          # prints the statements and their axioms
lake env leanchecker --fresh ConvexQuarticSix
```

The theorems depend on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. `SHA256SUMS.txt` lists the SHA-256 values of the other files.

## References

- G. Blekherman, *Convex forms that are not sums of squares*, [arXiv:0910.0656](https://arxiv.org/abs/0910.0656), 2009.
- B. El Khadir, *On sum of squares representation of convex forms and generalized Cauchy–Schwarz inequalities*, [arXiv:1909.07546](https://arxiv.org/abs/1909.07546), 2019.
- Y. Mao and J. Wang, *Every convex ternary sextic is a sum of squares*, [arXiv:2612.18636](https://arxiv.org/abs/2612.18636), 2026.
- J. Saunderson, *A convex form that is not a sum of squares*, Math. Oper. Res. 48 (2023), 569–582. [doi:10.1287/moor.2022.1273](https://doi.org/10.1287/moor.2022.1273)
- The mathlib Community, *The Lean mathematical library*, CPP 2020, 367–381. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)
