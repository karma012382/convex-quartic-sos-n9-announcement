import ConvexQuarticSix.GaussianGrid

/-! A positive functional on forms of degree at most sixteen, defined from the grid; it is constant on powers of the squared norm. -/

namespace SphereMoment

noncomputable section

open Finset

variable {n : ℕ}

def lift (f : V n → ℝ) (x : V n) := R x ^ 8 * f ((Real.sqrt (R x))⁻¹ • x)

def sphere (n : ℕ) : (V n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := avg (lift f)
  map_add' f g := by simp only [avg,lift,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [avg,lift,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma R_nonneg (x : V n) : 0 ≤ R x := sum_nonneg fun _ _ => sq_nonneg _

lemma R_scale (x : V n) (c : ℝ) : R (c • x) = c^2 * R x := by
  simp only [R,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]

lemma R_unit (x : V n) (hx : R x ≠ 0) : R ((Real.sqrt (R x))⁻¹ • x) = 1 := by
  rw [R_scale,inv_pow,Real.sq_sqrt (R_nonneg _),inv_mul_cancel₀ hx]

theorem positive (f : V n → ℝ) (h : ∀ x, R x = 1 → 0 ≤ f x) : 0 ≤ sphere n f := by
  apply avg_nonneg
  intro x
  unfold lift
  by_cases hx : R x = 0
  · simp [hx]
  exact mul_nonneg (by positivity) (h _ (R_unit x hx))

lemma mono_scale (a : Fin n → ℕ) (c : ℝ) (x : V n) :
    mon a (c • x) = c ^ deg a * mon a x := by
  simp only [mon,Pi.smul_apply,smul_eq_mul,mul_pow,prod_mul_distrib,deg,prod_pow_eq_pow_sum]

lemma radial_lift (a : Fin n → ℕ) (d : ℕ) (hd : d ≤ 8) (he : deg a = 2*d) :
    lift (mon a) = fun x => mon a x * R x ^ (8-d) := by
  funext x
  rw [lift,mono_scale,he,pow_mul,inv_pow,Real.sq_sqrt (R_nonneg _)]
  by_cases hx : R x = 0
  · by_cases hd' : d = 8
    · have hz : x = 0 := by
        ext i
        have h : x i ^ 2 ≤ R x := single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        change x i = 0
        nlinarith
      have hm : mon a x = 0 := by
        have hm := mono_scale a 0 x
        rw [zero_smul,← hz,he,hd'] at hm
        simpa using hm
      simp [hm]
    · simp [hx,show 8-d ≠ 0 by omega]
  rw [← mul_assoc,inv_pow,← pow_sub₀ _ hx hd,mul_comm]

theorem wick16 (a : Fin n → ℕ) (d : ℕ) (hd : d ≤ 8) (he : deg a = 2*d) :
    sphere n (mon a) = wick a * rise (n + 2*d) (8-d) := by
  change avg (lift (mon a)) = _
  rw [radial_lift a d hd he,radial a (8-d) (by omega),he]

theorem constant : sphere n (fun _ => 1) = rise n 8 := by
  have h := wick16 (n:=n) (fun _ => 0) 0 (by decide) (by simp [deg])
  simpa [show mon (fun _ : Fin n => 0) = (fun _ => 1) by ext; simp [mon],wick,moment] using h

end

end SphereMoment
