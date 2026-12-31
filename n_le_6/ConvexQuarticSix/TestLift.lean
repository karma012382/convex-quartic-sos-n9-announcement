import ConvexQuarticSix.QuadraticLift

/-! The test quantities are linear in the tensor and quadratic in the factor of the moment matrix. -/

set_option linter.unusedSimpArgs false

namespace SixTests

open SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2800000

set_option maxRecDepth 12000

lemma lin_mul (x : X) (i : I) : Lin (fun A : H6 => mul A x i) := by
  unfold mul
  exact Lin.sum fun j => (Lin.entry _ _).right _

lemma lin_bil (x y : X) : Lin (fun A : H6 => bil A x y) := by
  unfold bil
  exact Lin.sum fun i => Lin.left _ (lin_mul _ _)

lemma lin_act (T : Q6) (x y : X) : Lin (fun A : H6 => act T A x y) := by
  unfold act
  exact Lin.sum fun k => Lin.sum fun l => (Lin.entry _ _).right _

lemma lin_T (T : Q6) (x y z w : X) :
    Lin (fun A : H6 => T.f x y (mul A z) w) := by
  simp only [fun A => T.expand34 x y (mul A z) w]
  exact Lin.sum fun i => Lin.sum fun j => ((lin_mul _ _).right _).right _

lemma lin_basis (T : Q6) (x : X) (i : Fin 13) (j : I) :
    Lin (fun A : H6 => basis T A x i j) := by
  fin_cases i <;> simp only [basis,Fin.zero_eta,Fin.reduceFinMk,Matrix.cons_val,
    Pi.smul_apply,smul_eq_mul]
  · exact (lin_bil _ _).right _
  · exact Lin.tr.right _
  · exact lin_mul _ _
  · exact ((lin_bil _ _).right _).right _
  · simp only [fun A => T.s34 x x x (mul A x)]
    exact (lin_T _ _ _ _ _).right _
  · exact (Lin.left _ Lin.tr).right _
  · exact (lin_act _ _ _).right _
  · exact Lin.left _ (lin_mul _ _)
  · exact lin_mul _ _
  · exact (lin_bil _ _).right _
  · exact lin_T _ _ _ _ _
  · exact Lin.tr.right _
  · simp only [mul,lin,Matrix.of_apply]
    exact Lin.sum fun k => (lin_act _ _ _).right _

lemma lin_test (r : Fin 11) (T : Q6) (x : X) (i : I) :
    Lin (fun A : H6 => testvec r T A x i) := by
  simp only [testvec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Lin.sum fun j => Lin.left _ (lin_basis _ _ _ _)

lemma lin_U4 (r : Fin 11) (T : Q6) (k l i j : I) :
    Lin (fun A : H6 => U4 r T A k l i j) := by
  simp only [U4,Matrix.of_apply]
  refine Lin.add (Lin.add (Lin.add (Lin.add ?_ ?_) ?_) ?_) ?_
  · exact Lin.left _ (Lin.sum fun a => (Lin.entry _ _).right _)
  · exact Lin.left _ (Lin.sum fun a => (Lin.entry _ _).right _)
  · exact Lin.left _ (Lin.sum fun a => (Lin.entry _ _).right _)
  · exact Lin.left _ (Lin.sum fun a => (Lin.entry _ _).right _)
  · exact (Lin.left _ Lin.tr).right _

lemma lin_U2 (r : Fin 11) (T : Q6) (i j : I) :
    Lin (fun A : H6 => U2 r T A i j) := by
  simp only [U2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,lin,Matrix.of_apply]
  exact (Lin.left _ (Lin.entry _ _)).add (Lin.left _ (lin_act _ _ _))

lemma quad_upper (T : Q6) (f : H6 → H6) (h : ∀ i j, Lin (fun A => f A i j)) :
    Quad (fun A => upper T (f A)) := by
  simp only [upper,sq,QT.T2_eq]
  exact (Quad.sum fun i => Quad.sum fun j => (h _ _).prod (h _ _)).sub
    (Quad.sum fun p => Quad.sum fun q => ((h _ _).prod (h _ _)).right _)

def singleTest (r : Fin 11) (T : Q6) (A : H6) :=
  if r = 8 then ∑ k, ∑ l, upper T (U4 r T A k l)
  else if r = 9 then upper T (U2 r T A)
  else SphereMoment.sphere 6 (fun x => T.f x x (testvec r T A x) (testvec r T A x))

lemma quad_test (r : Fin 11) (T : Q6) : Quad (singleTest r T) := by
  unfold singleTest
  by_cases h : r = 8
  · simp only [singleTest,h,ite_true]
    exact Quad.sum fun i => Quad.sum fun j => quad_upper T _ (lin_U4 _ _ _ _)
  by_cases k : r = 9
  · simp only [singleTest,ite_eq_right h,ite_eq_left k]
    exact quad_upper T _ (lin_U2 _ _)
  simp only [singleTest,ite_eq_right h,ite_eq_right k]
  apply Quad.sphere
  intro x
  simp only [fun A => T.expand34 x x (testvec r T A x) (testvec r T A x)]
  exact Quad.sum fun i => Quad.sum fun j => ((lin_test _ _ _ _).prod (lin_test _ _ _ _)).right _

lemma lift_test (r : Fin 11) (T : Q6) (L : Dual 6) (H : P 6 → H6)
    (hH : ∀ p q, G L p q = ∑ a, H a p.1 p.2 * H a q.1 q.2) :
    L (fun y => singleTest r T (rankOne y)) = test r T H :=
  quad_test r T L H hH

end

end SixTests
