import ConvexQuarticSix.RowContract
import ConvexQuarticSix.MatrixS
import ConvexQuarticSix.MatrixU
import ConvexQuarticSix.MatrixV

/-! Every convex quartic form in at most six real variables is a sum of squares of quadratic forms. -/

namespace S6

open SixTests SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2400000

set_option maxRecDepth 18000

/-- Each test quantity on `y yᵀ` is the product of an integer row with a vector of twelve invariants. -/
theorem atom_value (T : Q6) (hu : T.Normal 1) (y : X) (r : Fin 11) :
    atom r T y = SixTests.dot (row r) (zs T y) := by
  unfold atom singleTest
  by_cases h : r = 8
  · subst r; rw [ite_eq_left rfl,evaluateU]
    simp only [umat_entry T hu]
    rw [contract_dot,funext contract8]
  rw [ite_eq_right h]
  by_cases k : r = 9
  · subst r; rw [ite_eq_left rfl,u2 9 T hu,upper_sum]
    change (∑ i, ∑ j, ((Vv 9 i:ℝ)*Vv 9 j)*pairV T y i j) = _
    simp only [vmat_entry T hu]
    rw [contract_dot,funext contract9]
  rw [ite_eq_right k]
  change sphereSum T r y = _
  rw [S6.evalS T hu]
  simp only [smat_entry T hu,coeff]
  rw [contract_dot,contracted r h k]

/-- The weighted sum of the eleven rows leaves only the first two invariants. -/
theorem scalar : SixTests.Scalar := by
  intro T hu y
  let v := zs T y
  have hr (r : Fin 11) : atom r T y = SixTests.dot (row r) v := atom_value T hu y r
  simp only [weighted,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hr]
  rw [show (∑ i, (weight i:ℝ) * SixTests.dot (row i) v) = SixTests.dot col v from by
    simp only [SixTests.dot,col,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_assoc]
    exact sum_comm,SixTests.dot]
  have e : (∑ j : Fin 12, (col j:ℝ)*v j) = ∑ j ∈ ({0,1} : Finset (Fin 12)), (col j:ℝ)*v j := by
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    rw [certificate.2.2.2 j hj.1 hj.2,Int.cast_zero,zero_mul]
  rw [e,sum_insert (by decide),sum_singleton,show v 0 = _ from zs0 T hu y,show v 1 = _ from zs1 T hu y]

/-- Every convex quartic form in at most six real variables is a sum of squares of quadratic forms. -/
theorem convex_quartic_sos {n : ℕ} (hn : n ≤ 6) (p : MvPolynomial (Fin n) ℝ)
    (hp : p.IsHomogeneous 4) (hc : ConvexOn ℝ Set.univ fun x => MvPolynomial.eval x p) :
    (∃ (m : ℕ) (s : Fin m → MvPolynomial (Fin n) ℝ),
      (∀ a, (s a).IsHomogeneous 2) ∧ p = ∑ a, s a ^ 2) ∧ IsSumSq p :=
  six_scalar scalar hn p hp hc

end

end S6
