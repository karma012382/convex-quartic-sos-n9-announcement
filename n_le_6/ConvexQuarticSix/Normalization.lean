import ConvexQuarticSix.FiveVariables

/-! Reduction of the sum-of-squares statement in N variables to normalised, positive definite tensors in at most N variables. -/

namespace QuarticNormalization

open Finset MvPolynomial ConvexQuartic

section GeneralNormal

variable {n : ℕ}

/-- Rescaling a tensor by a positive scalar `c` multiplies `T.f` by `c ^ 4`. -/
lemma normal_smul_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : QT (ι → ℝ)) (r c : ℝ) (hU : T.Normal r) :
    (T.comp (c • LinearMap.id)).Normal (c ^ 4 * r) := by
  intro i j
  have h1 : ∀ k, (T.comp (c • LinearMap.id)).f (Pi.single k 1) (Pi.single k 1)
      (Pi.single i 1) (Pi.single j 1)
      = c ^ 4 * T.f (Pi.single k 1) (Pi.single k 1) (Pi.single i 1) (Pi.single j 1) := by
    intro k
    show T.f (c • Pi.single k 1) (c • Pi.single k 1) (c • Pi.single i 1) (c • Pi.single j 1) = _
    simp only [T.smul1, T.smul2, T.smul3, T.smul4]
    ring
  simp_rw [h1, ← mul_sum, hU i j]
  split_ifs <;> ring

/-- Every positive definite convex quartic tensor on `ℝⁿ`, `n ≥ 1`, has an invertible linear pullback
with `∑ₖ T(e_k,e_k,e_i,e_j) = δ_ij`. -/
theorem general_normal_one (hn : 1 ≤ n) (T : QT (Fin n → ℝ)) (hT : T.Conv)
    (hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.det ≠ 0 ∧
      (T.comp (Matrix.vecMulLinear M)).Normal 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨S, hS, hmin⟩ := T.exists_min hT hpd
  obtain ⟨r, -, hU⟩ := T.stationary hT S hS fun M hM => hmin M hM
  let i0 : Fin n := ⟨0, hn⟩
  have hSi0_ne : S i0 ≠ 0 := by
    intro h0
    have hdet0 : S.det = 0 := Matrix.det_eq_zero_of_row_eq_zero i0 fun j => by
      simpa using congrFun h0 j
    linarith
  have hr_pos : 0 < r := by
    have hdiag := hU i0 i0
    simp only [ite_true] at hdiag
    rw [← hdiag]
    exact lt_of_lt_of_le (hpd (S i0) hSi0_ne)
      (single_le_sum (f := fun k => T.f (S k) (S k) (S i0) (S i0))
        (fun k _ => hT _ _) (mem_univ i0))
  let c : ℝ := (Real.sqrt (Real.sqrt r))⁻¹
  have hc_pos : 0 < c := by positivity
  have hc4 : c ^ 4 * r = 1 := by
    have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
    have h2 : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt (Real.sqrt_nonneg r)
    have h4 : Real.sqrt (Real.sqrt r) ^ 4 = r := by
      calc Real.sqrt (Real.sqrt r) ^ 4 = (Real.sqrt (Real.sqrt r) ^ 2) ^ 2 := by ring
        _ = Real.sqrt r ^ 2 := by rw [h2]
        _ = r := h1
    have hne : Real.sqrt (Real.sqrt r) ≠ 0 := by positivity
    dsimp only [c]
    rw [inv_pow, inv_mul_eq_one₀ (pow_ne_zero 4 hne)]
    exact h4
  refine ⟨c • S, ?_, ?_⟩
  · rw [Matrix.det_smul, hS, mul_one, Fintype.card_fin]
    exact pow_ne_zero n hc_pos.ne'
  · have hL : ∀ k, Matrix.vecMulLinear S (Pi.single k 1) = S k := by
      intro k; ext m; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    have hUS : (T.comp (Matrix.vecMulLinear S)).Normal r := by
      intro i j
      show ∑ k, T.f (Matrix.vecMulLinear S (Pi.single k 1)) (Matrix.vecMulLinear S (Pi.single k 1))
        (Matrix.vecMulLinear S (Pi.single i 1)) (Matrix.vecMulLinear S (Pi.single j 1)) = _
      simp only [hL]
      exact hU i j
    have hcomp : T.comp (Matrix.vecMulLinear (c • S)) =
        (T.comp (Matrix.vecMulLinear S)).comp (c • LinearMap.id) := by
      cases T
      simp only [QT.comp, QT.mk.injEq]
      funext x y z w
      have hsm : ∀ v, Matrix.vecMulLinear (c • S) v = Matrix.vecMulLinear S (c • v) := by
        intro v; ext m; simp [Matrix.vecMul, dotProduct, mul_sum, mul_comm]
      simp only [hsm, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hcomp, ← hc4]
    exact normal_smul_vec (T.comp (Matrix.vecMulLinear S)) r c hUS

/-- For a normalised convex quartic tensor and a symmetric matrix `H`, the pairing `T(H,H)` lies
between `-‖H‖²` and `‖H‖²`, where `‖H‖²` is the sum of the squares of the entries. -/
theorem general_hs_contraction_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : QT (ι → ℝ)) (hT : T.Conv) (hU : T.Normal 1)
    (H : Matrix ι ι ℝ) (hH : H.IsSymm) :
    -(∑ i, ∑ j, H i j ^ 2) ≤ T.T2 H H ∧ T.T2 H H ≤ ∑ i, ∑ j, H i j ^ 2 := by
  obtain ⟨l, z, h1, h2, h3⟩ := ConvexQuartic.spec H hH
  have hone : ∀ i j, (1 : Matrix ι ι ℝ) i j = ∑ a, (1 : ℝ) * (z a i * z a j) := by
    intro i j; rw [Matrix.one_apply, ← h2]; simp
  have hT2 : T.T2 H H = ∑ a, ∑ b, l a * l b * T.f (z a) (z a) (z b) (z b) := by
    simpa [mul_assoc] using T.T2_decomp H H l l z h1 h1
  have hrow : ∀ a, ∑ b, T.f (z a) (z a) (z b) (z b) = 1 := by
    intro a
    have k1 := T.T2_decomp 1 (Matrix.of fun i j => z a i * z a j)
      (fun _ => 1) (fun c => if c = a then 1 else 0) z hone (fun i j => by simp)
    rw [T.T2_one 1 hU, one_mul] at k1
    have ktr : (Matrix.of fun i j => z a i * z a j).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      rw [h3]; simp
    rw [ktr] at k1
    simp only [one_mul, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at k1
    simpa [T.swap] using k1.symm
  have hFrob : ∑ i, ∑ j, H i j ^ 2 = ∑ a, l a ^ 2 := by
    rw [QT.sq_trace H hH]
    let Z : Matrix ι ι ℝ := Matrix.of z
    have hZZ : Z.transpose * Z = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply, ← h2]; rfl
    have hHZ : H = Z.transpose * Matrix.diagonal l * Z := by
      ext i j
      rw [Matrix.mul_apply, h1]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_diagonal]
      simp only [Z, Matrix.transpose_apply, Matrix.of_apply]; ring
    calc (H * H).trace
        = (Z.transpose * (Matrix.diagonal l * (Z * Z.transpose) * Matrix.diagonal l * Z)).trace := by
            rw [hHZ]; simp only [mul_assoc]
      _ = ((Matrix.diagonal l * (Z * Z.transpose) * Matrix.diagonal l * Z) * Z.transpose).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Matrix.diagonal l * (Z * Z.transpose) * Matrix.diagonal l * (Z * Z.transpose)).trace := by
            simp only [mul_assoc]
      _ = (Matrix.diagonal l * Matrix.diagonal l).trace := by
            have hZZ' : Z * Z.transpose = 1 := by
              ext a b
              rw [Matrix.mul_apply, Matrix.one_apply]
              simpa [Z, Matrix.transpose_apply, Matrix.of_apply] using h3 a b
            rw [hZZ', mul_one, mul_one]
      _ = ∑ a, l a ^ 2 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            exact sum_congr rfl fun a _ => (sq (l a)).symm
  have hsum_half : ∑ a, ∑ b, ((l a ^ 2 + l b ^ 2) / 2) * T.f (z a) (z a) (z b) (z b)
      = ∑ a, l a ^ 2 := by
    have h1s : ∑ a, ∑ b, (l a ^ 2 / 2) * T.f (z a) (z a) (z b) (z b) = (∑ a, l a ^ 2) / 2 := by
      rw [sum_div]
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum, hrow a, mul_one]
    have h2s : ∑ a, ∑ b, (l b ^ 2 / 2) * T.f (z a) (z a) (z b) (z b) = (∑ b, l b ^ 2) / 2 := by
      rw [sum_comm, sum_div]
      refine sum_congr rfl fun b _ => ?_
      have hcol : ∑ a, T.f (z a) (z a) (z b) (z b) = 1 := by
        simpa [T.swap] using hrow b
      rw [← mul_sum, hcol, mul_one]
    have hsplit : ∑ a, ∑ b, ((l a ^ 2 + l b ^ 2) / 2) * T.f (z a) (z a) (z b) (z b)
        = (∑ a, ∑ b, (l a ^ 2 / 2) * T.f (z a) (z a) (z b) (z b))
        + (∑ a, ∑ b, (l b ^ 2 / 2) * T.f (z a) (z a) (z b) (z b)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun b _ => by ring
    rw [hsplit, h1s, h2s]
    ring
  rw [hT2, hFrob]
  constructor
  · rw [← hsum_half, ← sum_neg_distrib]
    refine sum_le_sum fun a _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun b _ => ?_
    have hM := hT (z a) (z b)
    nlinarith [sq_nonneg (l a + l b)]
  · rw [← hsum_half]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have hM := hT (z a) (z b)
    nlinarith [sq_nonneg (l a - l b)]

/-- The same two bounds for every square matrix. -/
theorem general_hs_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : QT (ι → ℝ)) (hT : T.Conv) (hU : T.Normal 1) (A : Matrix ι ι ℝ) :
    -(∑ i, ∑ j, A i j ^ 2) ≤ T.T2 A A ∧ T.T2 A A ≤ ∑ i, ∑ j, A i j ^ 2 := by
  let H : Matrix ι ι ℝ := (1 / 2 : ℝ) • (A + A.transpose)
  have hHs : H.IsSymm := by
    dsimp only [H]; unfold Matrix.IsSymm
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have e1 : T.T2 H H = T.T2 A A := by
    dsimp only [H]
    simp only [QT.T2_smul_left, QT.T2_smul_right, QT.T2_add_left, QT.T2_add_right,
      QT.T2_transpose_left, QT.T2_transpose_right]
    ring
  have e3 : ∑ i, ∑ j, H i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
    have hsw : ∑ i, ∑ j, A j i ^ 2 = ∑ i, ∑ j, A i j ^ 2 := sum_comm
    have : 2 * ∑ i, ∑ j, H i j ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 + ∑ i, ∑ j, A j i ^ 2 := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      simp only [H, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      nlinarith [sq_nonneg (A i j - A j i)]
    linarith
  have ⟨hlo, hhi⟩ := general_hs_contraction_symm T hT hU H hHs
  rw [e1] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- If every normalised, positive definite convex quartic tensor in `1 ≤ k ≤ N` variables is a sum of
squares, then so is every convex quartic tensor in at most `N` variables. -/
theorem general_tensor_sos_of_normalized (N : ℕ)
    (hnorm : ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ T : QT (Fin k → ℝ),
      T.Conv → (∀ x, x ≠ 0 → 0 < T.f x x x x) → T.Normal 1 →
      IsSOS fun x => T.f x x x x) :
    ∀ (n : ℕ), n ≤ N → ∀ T : QT (Fin n → ℝ), T.Conv → IsSOS fun x => T.f x x x x := by
  intro n
  induction n with
  | zero =>
    intro _ T _
    refine ⟨0, fun a => a.elim0, fun x => ?_⟩
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    dsimp only
    rw [T.zero1]
    simp
  | succ m ih =>
    intro hn T hT
    by_cases hpd : ∀ x, x ≠ 0 → 0 < T.f x x x x
    · obtain ⟨M, hMdet, hUM⟩ := general_normal_one (Nat.succ_pos m) T hT hpd
      have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
      have hinv : ∀ x, Matrix.vecMulLinear M (Matrix.vecMulLinear M⁻¹ x) = x := by
        intro x
        rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul,
          Matrix.nonsing_inv_mul M hMunit, Matrix.vecMul_one]
      have hpdM : ∀ x, x ≠ 0 → 0 < (T.comp (Matrix.vecMulLinear M)).f x x x x := by
        intro x hx
        apply hpd
        intro h0
        have := congrArg (Matrix.vecMulLinear M⁻¹) h0
        rw [map_zero, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
          Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hMunit, Matrix.vecMul_one] at this
        exact hx this
      have hsos := hnorm (m + 1) (Nat.succ_pos m) hn (T.comp (Matrix.vecMulLinear M))
        (fun x y => hT _ _) hpdM hUM
      have hpull := hsos.pull (Matrix.vecMulLinear M⁻¹)
      have heq : (fun x => T.f x x x x) =
          fun x => (T.comp (Matrix.vecMulLinear M)).f
            (Matrix.vecMulLinear M⁻¹ x) (Matrix.vecMulLinear M⁻¹ x)
            (Matrix.vecMulLinear M⁻¹ x) (Matrix.vecMulLinear M⁻¹ x) := by
        funext x
        show T.f x x x x = T.f (Matrix.vecMulLinear M (Matrix.vecMulLinear M⁻¹ x)) _ _ _
        rw [hinv]
      rw [heq]
      exact hpull
    · push Not at hpd
      obtain ⟨u, hu0, hu1⟩ := hpd
      have hu : T.f u u u u = 0 := le_antisymm hu1 (hT u u)
      obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (funext h)
      let J : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun y => k.insertNth 0 y
          map_add' := fun y y' => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp
          map_smul' := fun c y => by
            ext i; refine Fin.succAboveCases k ?_ (fun i => ?_) i <;> simp }
      let P : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        { toFun := fun x j => x (k.succAbove j) - x k / u k * u (k.succAbove j)
          map_add' := fun y y' => by ext i; simp; ring
          map_smul' := fun c y => by ext i; simp; ring }
      have hJP : ∀ x, J (P x) = x + (-(x k / u k)) • u := by
        intro x; ext i
        refine Fin.succAboveCases k ?_ (fun i => ?_) i
        · simp [J, hk]
        · simp [J, P]; ring
      have hsub := ih (by omega) (T.comp J) (fun x y => hT _ _)
      have hpull := hsub.pull P
      have heq : (fun x => T.f x x x x) =
          fun x => (T.comp J).f (P x) (P x) (P x) (P x) := by
        funext x
        show T.f x x x x = T.f (J (P x)) (J (P x)) (J (P x)) (J (P x))
        rw [hJP, T.shift hT u hu]
      rw [heq]
      exact hpull

/-- The same reduction for convex quartic forms given as polynomials. -/
theorem general_convex_quartic_sos_of_normalized (N : ℕ)
    (hnorm : ∀ (k : ℕ), 1 ≤ k → k ≤ N → ∀ T : QT (Fin k → ℝ),
      T.Conv → (∀ x, x ≠ 0 → 0 < T.f x x x x) → T.Normal 1 →
      IsSOS fun x => T.f x x x x)
    {n : ℕ} (hn : n ≤ N) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x : Fin n → ℝ => eval x p) :
    (∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2) ∧ IsSumSq p := by
  have hT : (tens p).Conv := conv_of_convexOn _ (by simpa only [tens_eval p hp] using hc)
  have hsos := general_tensor_sos_of_normalized N hnorm n hn (tens p) hT
  have hpoly := sos_poly p (by simpa only [tens_eval p hp] using hsos)
  refine ⟨hpoly, ?_⟩
  obtain ⟨m, s, -, rfl⟩ := hpoly
  exact IsSumSq.sum fun a _ => by rw [sq]; exact IsSumSq.mul_self _

end GeneralNormal

end QuarticNormalization
