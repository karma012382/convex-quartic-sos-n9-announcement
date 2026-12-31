# Convex quartic forms in at most nine variables are sums of squares

Kangsu Kim (KΛRMA Research) · ORCID 0009-0003-3133-8151 · KARMA082@proton.me · 31 December 2026

**Theorem.** Let n ≤ 9 and let f be a convex quartic form in n real variables. Then f is a sum of squares of real quadratic forms. If f is positive definite, it lies in the interior of the cone of sums of squares.

The proof reduces the statement to three exact integer identities, one for each of m = 7, 8, 9. They are stored in `certificate_n7.json`, `certificate_n8.json` and `certificate_n9.json`. The program `verify.py` rebuilds every entry in integer arithmetic. Sections 1 to 3 are a written proof.

## 1. Normalization and duality

Let V be the space of real symmetric m × m matrices with ⟨X,Y⟩ = tr(XY). Write f(x) = Σ F_{ijkl} x_i x_j x_k x_l with F fully symmetric, and put

F(X)_{ij} = Σ_{kl} F_{ijkl} X_{kl}, B(X,Y) = ⟨X, F(Y)⟩, P_x = xxᵀ, R = xᵀx.

Then f(x) = B(P_x,P_x) and D²f(x)[y,y] = 12 B(P_x,P_y). Hence f is convex exactly when B(P_x,P_y) ≥ 0 for all x, y, that is, when F maps positive semidefinite matrices to positive semidefinite matrices. A convex form is even, so f ≥ 0.

**Normalization.** Assume first that f(x) ≥ b|x|⁴ with b > 0. Minimize B(S,S) over S ≻ 0 with det S = 1. For a standard Gaussian vector u,

3B(S,S) = E f(S^{1/2}u) ≥ b((tr S)² + 2 tr S²),

so sublevel sets are bounded, and det S = 1 keeps the eigenvalues away from 0. A minimizer exists and satisfies F(S) = ρS⁻¹ with ρ = B(S,S)/m > 0. Replacing f(x) by ρ⁻¹f(S^{1/2}x) gives F(I) = I. An invertible change of variables and a positive factor preserve both convexity and the property of being a sum of squares.

**Duality.** The cone of sums of squares of quadratic forms is closed. Indeed the average over the unit sphere of the outer product of the vector of quadratic monomials is positive definite, which bounds the Gram matrices of a convergent sequence. Let L ≠ 0 be a linear functional that is nonnegative on squares and set G_{ijkl} = L(x_i x_j x_k x_l). This tensor is fully symmetric and positive semidefinite on V, so

G_{ijkl} = Σ_s (H_s)_{ij}(H_s)_{kl}

with H_s in V. Moreover L(R²) = Σ_{ij} G_{ijij} > 0 and L(f) = Σ F_{ijkl}G_{ijkl}. No normalization is imposed on G beyond scaling. If L(f) > 0 for every such L, then f is in the interior of the cone by separation in finite dimension.

**Singular forms and fewer variables.** For general convex f apply the result to f + εR² and let ε decrease to 0. The cone is closed. For fewer than m variables add the fourth powers of the missing variables, apply the theorem in m variables and restrict. Thus m = 9 alone implies the theorem for all n ≤ 9. The cases m = 7 and m = 8 have their own certificates.

## 2. Two matrix inequalities

Since B(P_{x+y}, P_{x−y}) = f(x) + f(y) − 2B(P_x,P_y) and the left side is nonnegative, scaling x by t and y by 1/t gives B(P_x,P_y) ≤ (f(x)f(y))^{1/2}.

Let A, C be positive semidefinite of ranks u, v > 0. Factor A = MMᵀ and C = NNᵀ, and multiply M and N by independent uniform vectors on the spheres of radius u^{1/2} and v^{1/2}. The outer products average to A and C, and f averages to 3u B(A,A)/(u+2) and 3v B(C,C)/(v+2). Hence

B(A,C) ≤ 3 (uv/((u+2)(v+2)))^{1/2} (B(A,A)B(C,C))^{1/2}.

Let κ = a/b, where (a,b) = (31,100), (1,3), (35,100) for m = 7, 8, 9. For all u, v ≥ 1 with u + v ≤ m,

9uv(b−a)² ≤ (u+2)(v+2)(b+a)².

Write X = X₊ − X₋ for X in V. The two displays and the inequality between arithmetic and geometric means give −B(X,X) ≤ κ B(|X|,|X|).

With F(I) = I, the map F preserves the order interval [−I, I], so every eigenvalue of the self-adjoint map F on V has absolute value at most 1. Therefore B(|X|,|X|) ≤ ‖X‖². Apply this to the traceless part of X, which is orthogonal to I for B because F(I) = I. Extend B to all real matrices by contraction, so that F annihilates the antisymmetric part. For every real m × m matrix U,

(U1) ‖U‖² − B(U,U) ≥ 0,

(U2) ma‖U‖² − (a+b)(tr U)² + mb B(U,U) ≥ 0.

Both also hold with U replaced by (U + Uᵀ)/2.

## 3. Test expressions and integer rows

A monomial [k, P, E] is built from one matrix H_s, with label 0 and two legs, and k ≤ 2 copies of F, with labels 1 to k and four legs each. The list E gives the pairs of legs that are contracted. The list P gives the labels of the free legs in order. The label −1 denotes a fresh copy of a vector x.

* **sphere.** P has one entry, so an integer combination of monomials is a vector y_s(x). Convexity gives Σ_s E_{|x|=1} B(P_x, P_{y_s(x)}) ≥ 0. It is multiplied by ∏_{i<12}(m+2i). The moment of degree 2d on the unit sphere is the sum over all pairings of products of Kronecker deltas, divided by ∏_{i<d}(m+2i).
* **upper, lower.** P has p = 2 or 4 entries. The first two are the row and the column, the others are auxiliary indices that are held fixed. Apply (U1) or (U2) to each matrix and sum over s and over the auxiliary indices.
* **upper, lower, symmetrized.** Used only for m = 9, with p = 4 or 6. The list of p-leg monomials is enlarged by tensors in which the row index, or both the row and the column index, are tied to auxiliary indices by a Kronecker delta. These are marked −2 and −3 in P. Apply twice (U1) or (U2) to the symmetric part of each matrix.

Summing over s joins two copies of H_s to one copy of G. Every test becomes an integer combination of complete contractions of one G and at most five copies of F. A contraction is a multigraph in which every vertex has degree 4 and vertex 0 is G. A loop at a vertex F is removed with F(I) = I, and a free loop gives the factor m. Loops at G are kept. Copies of F may be permuted. There are 119 multigraphs. The first is L(R²) and the second is L(f).

| m | blocks in order | rows |
|---:|---|---:|
| 7 | sphere; upper p = 4; lower p = 4 | 118 |
| 8 | sphere; upper p = 4; lower p = 4 | 118 |
| 9 | sphere; upper and lower p = 2; symmetrized upper and lower p = 4; symmetrized upper and lower p = 6 | 118 |

Each certificate lists terms [w, j, v]. Here w is a positive integer weight, j the number of the block and v an integer vector of coefficients in the block. Let T_j ≥ 0 denote the value of the j-th term before weighting. In all three cases the weighted sum of the integer rows vanishes in columns 3 to 119, and

0 ≤ Σ_j w_j T_j = A_m L(f) − C_m L(R²), with A_m, C_m > 0.

| m | verified bound for C_m/A_m | ⌊10¹² C_m/A_m⌋ |
|---:|---:|---:|
| 7 | > 1/500 | 2,151,769,791 |
| 8 | > 115/10000 | 11,525,055,932 |
| 9 | > 3/10000 | 331,689,699 |

Hence L(f) > 0 for every nonzero L that is nonnegative on squares. This proves the theorem. ∎

## 4. What was checked

`verify.py` enumerates all monomials, rebuilds the 3 × 118 × 119 integer entries, compares them with the stored rows, checks the rank inequality of Section 2 and performs the elimination. It uses Python integers and the standard library only.

~~~sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

The first command exits with 0. The second changes one weight in each certificate and exits with 1.

The analytic part, Sections 1 and 2, is a written proof and is not formalized in a proof assistant. The arguments collected here and the certificates were re-derived in separate internal audits by AI models different from the one that produced them. Large language models (Claude Opus, Gemini and GPT/Codex) were used in proof search, exact verification and drafting. I reviewed all results, and take full responsibility for the content.
