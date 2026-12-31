import ConvexQuarticSix.TestLift

/-! Reduction of the theorem in at most six variables to one scalar identity. -/

namespace SixTests

open SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 1900000

set_option maxRecDepth 12000

def atom (r : Fin 11) (T : Q6) : X → ℝ := fun y => singleTest r T (rankOne y)

/-- Each test quantity on `y yᵀ` is a sum of squares in `y`. -/
theorem atom_sos (r : Fin 11) (T : Q6) (hc : T.Conv) (hu : T.Normal 1) : IsSOS (atom r T) := by
  by_contra hn
  obtain ⟨L,hl,hp⟩ := separate hn
  obtain ⟨H,hH⟩ := factor L hp
  unfold atom at hl
  rw [lift_test r T L H hH] at hl
  exact (test_pos T hc hu H r).not_gt hl

def weighted (T : Q6) : X → ℝ := ∑ r, (weight r : ℝ) • atom r T

theorem weighted_sos (T : Q6) (hc : T.Conv) (hu : T.Normal 1) : IsSOS (weighted T) := by
  by_contra hn
  obtain ⟨L,hl,hp⟩ := separate hn
  simp only [weighted,map_sum,map_smul,smul_eq_mul] at hl
  exact (sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast (certificate.1 i).le :
    (0:ℝ) ≤ weight i) (hp _ (atom_sos i T hc hu))).not_gt hl

/-- The scalar identity: a weighted sum of the test quantities on `y yᵀ` equals a multiple of
`T(y,y,y,y)` plus a multiple of `‖y‖⁴`. -/
def Scalar : Prop := ∀ T : Q6, T.Normal 1 → ∀ y : X,
  weighted T y = (col 0 : ℝ) * norm4 y + (col 1 : ℝ) * poly T y

def radius6 : ℝ := -(col 0 : ℝ) / (col 1 : ℝ)

theorem radius6_gt : 1/100 < radius6 := by
  have a : (0:ℝ) < col 1 := by exact_mod_cast certificate.2.1
  have b : (col 1:ℝ) + 100 * col 0 < 0 := by exact_mod_cast certificate.2.2.1
  rw [radius6,lt_div_iff₀ a]
  linarith

theorem strong_sos (he : Scalar) (T : Q6) (hc : T.Conv) (hu : T.Normal 1) :
    IsSOS (poly T - radius6 • norm4) := by
  have a : (0:ℝ) < col 1 := by exact_mod_cast certificate.2.1
  have h := weighted_sos T hc hu
  have eq : poly T - radius6 • norm4 = (col 1 : ℝ)⁻¹ • weighted T + (0:ℝ) • weighted T := by
    funext y
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he T hu,radius6]
    field_simp
    ring
  rw [eq]
  exact mix h h (inv_pos.mpr a).le le_rfl

theorem direct_sos (he : Scalar) (T : Q6) (hc : T.Conv) (hu : T.Normal 1) :
    IsSOS (poly T) := by
  have hn : IsSOS (norm4 (n:=6)) := by
    let v : P 6 → ℝ := fun p => if p.1 = p.2 then 1 else 0
    refine IsSOS.of_fintype (κ := Unit) (fun _ => quad v) ?_
    intro x
    simp [quad_eq,evalQ,v,Fintype.sum_prod_type,ite_mul,norm4,sq]
  have hr := strong_sos he T hc hu
  simpa using mix hr hn (a:=1) (b:=radius6) zero_le_one (le_trans (by norm_num) radius6_gt.le)

theorem six_scalar (he : Scalar) {n : ℕ} (hn : n ≤ 6) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x => MvPolynomial.eval x p) :
    (∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2) ∧ IsSumSq p := by
  refine QuarticNormalization.general_convex_quartic_sos_of_normalized 6 ?_ hn p hp hc
  intro k _ hk T hT _ hu
  by_cases h : k = 6
  · subst k; exact direct_sos he T hT hu
  · have hs := tensor_sos k (by omega) T hT 0 (by simp) (fun x => by simpa using hT x x)
    simpa using hs

end

end SixTests
