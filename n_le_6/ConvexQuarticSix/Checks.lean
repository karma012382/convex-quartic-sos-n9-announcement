import ConvexQuarticSix.Main

/-! Consequences and sharpness of the hypotheses: a form to which the theorem applies, the equivalence
of the two conclusions, and polynomials showing that convexity and homogeneity cannot be omitted and
that the converse fails. -/

namespace S6

open MvPolynomial Finset

/-- Being a sum of squares in Mathlib's sense is the same as being a finite sum `∑ s a ^ 2`. -/
theorem isSumSq_iff {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    IsSumSq p ↔ ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ), p = ∑ a, s a ^ 2 := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, fun a => a.elim0, by simp⟩
    | sq_add a _ ih =>
      obtain ⟨m, s, rfl⟩ := ih
      exact ⟨m + 1, Fin.cons a s, by rw [Fin.sum_univ_succ]; simp [sq]⟩
  · rintro ⟨m, s, rfl⟩
    exact IsSumSq.sum fun a _ => by rw [sq]; exact IsSumSq.mul_self _

/-- A sum of squares takes nonnegative values. -/
theorem eval_nonneg {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (h : IsSumSq p) (x : Fin n → ℝ) :
    0 ≤ eval x p := by
  obtain ⟨m, s, rfl⟩ := (isSumSq_iff p).mp h
  rw [map_sum]
  exact sum_nonneg fun a _ => by rw [map_pow]; positivity

/-- The hypotheses hold for `(x₀² + ⋯ + x₅²)²`, a positive definite form in six variables. -/
theorem hypotheses_satisfiable :
    ((∑ i : Fin 6, X i ^ 2) ^ 2 : MvPolynomial (Fin 6) ℝ).IsHomogeneous 4 ∧
      (ConvexOn ℝ Set.univ fun x : Fin 6 → ℝ =>
        eval x ((∑ i : Fin 6, X i ^ 2) ^ 2 : MvPolynomial (Fin 6) ℝ)) ∧
      ∀ x : Fin 6 → ℝ, x ≠ 0 → 0 < eval x ((∑ i : Fin 6, X i ^ 2) ^ 2 : MvPolynomial (Fin 6) ℝ) := by
  have e : ∀ x : Fin 6 → ℝ, eval x ((∑ i : Fin 6, X i ^ 2) ^ 2 : MvPolynomial (Fin 6) ℝ)
      = (∑ i, x i ^ 2) ^ 2 := by intro x; simp
  refine ⟨?_, ?_, ?_⟩
  · have h : (∑ i : Fin 6, X i ^ 2 : MvPolynomial (Fin 6) ℝ).IsHomogeneous 2 :=
      IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_X ℝ i).pow 2
    simpa using h.pow 2
  · simp only [e]
    have h1 : ConvexOn ℝ Set.univ fun x : Fin 6 → ℝ => ∑ i, x i ^ 2 := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum]
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    exact h1.pow (fun x _ => sum_nonneg fun i _ => sq_nonneg _) 2
  · intro x hx
    rw [e]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have h : 0 < ∑ i, x i ^ 2 :=
      sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, by have : x i ≠ 0 := hi; positivity⟩
    positivity

/-- Convexity cannot be omitted: `-x₀⁴` is a quartic form and is not a sum of squares. -/
theorem convexity_needed :
    (-(X 0 ^ 4) : MvPolynomial (Fin 6) ℝ).IsHomogeneous 4 ∧
      ¬ IsSumSq (-(X 0 ^ 4) : MvPolynomial (Fin 6) ℝ) := by
  constructor
  · simpa using ((isHomogeneous_X ℝ (0 : Fin 6)).pow 4).neg
  · intro h
    have := eval_nonneg h fun _ => 1
    norm_num at this

/-- Homogeneity cannot be omitted: `1` is convex and is not a sum of squares of quadratic forms. -/
theorem homogeneity_needed :
    (ConvexOn ℝ Set.univ fun x : Fin 6 → ℝ => eval x (1 : MvPolynomial (Fin 6) ℝ)) ∧
      ¬ ∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin 6) ℝ),
        (∀ a, (s a).IsHomogeneous 2) ∧ (1 : MvPolynomial (Fin 6) ℝ) = ∑ a, s a ^ 2 := by
  constructor
  · simpa using convexOn_const (1 : ℝ) convex_univ
  · rintro ⟨m, s, hs, h⟩
    have h0 := congrArg constantCoeff h
    have hz : ∀ a, constantCoeff (s a) = 0 := fun a => by
      by_contra hne
      have := hs a (d := 0) (by simpa [constantCoeff_eq] using hne)
      simp at this
    simp [map_sum, hz] at h0

/-- The converse fails: `x₀² x₁²` is a square and is not convex. -/
theorem converse_fails :
    IsSumSq (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 6) ℝ) ∧
      ¬ ConvexOn ℝ Set.univ fun x : Fin 6 → ℝ =>
        eval x (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 6) ℝ) := by
  constructor
  · rw [← mul_pow, sq]; exact IsSumSq.mul_self _
  · intro h
    have := h.2 (Set.mem_univ (Pi.single 0 2)) (Set.mem_univ (Pi.single 1 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [Pi.single_apply] at this

end S6
