import ConvexQuarticSix.Petals

/-! Each sphere test written as a finite sum of pairings. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment ConvexQuartic

noncomputable section

set_option maxHeartbeats 2200000

set_option maxRecDepth 9000

abbrev IX := Fin 13

def coeff (r : Fin 11) (i : IX) : ℝ := vector r i

lemma dir (r : Fin 11) (T : Q6) (x y a : X) :
    d a (testvec r T (rankOne y) x) =
    ∑ i, coeff r i * d a (basis T (rankOne y) x i) := by
  unfold testvec d coeff
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma toPair (T : Q6) (hu : T.Normal 1) (y : X) (i j : IX) :
    pairS T y i j = sphere 6 (fun x => A T fun a => d a x ^ 2 *
       d a (basis T (rankOne y) x i) * d a (basis T (rankOne y) x j)) := by
  unfold pairS
  rw [exch]
  apply congrArg (sphere 6);funext x
  unfold E
  simp only [avl,avr,represent T hu]

def sphereSum (T : Q6) (r : Fin 11) (y : X) :=
    sphere 6 (fun x => T.f x x (testvec r T (rankOne y) x) (testvec r T (rankOne y) x))

lemma evalS (T : Q6) (hu : T.Normal 1) (r : Fin 11) (y : X) :
    sphereSum T r y = ∑ i, ∑ j, (coeff r i * coeff r j) * pairS T y i j := by
  have e (x a : X) : d a x * d a x * d a (testvec r T (rankOne y) x) * d a (testvec r T (rankOne y) x) =
      ∑ i, ∑ j, (coeff r i * coeff r j) * (d a x ^ 2 *
       d a (basis T (rankOne y) x i) * d a (basis T (rankOne y) x j)) := by
    rw [dir,mul_assoc (d a x*d a x),sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [sphereSum,← A4 T,e,avsum,avl,toPair T hu]

end

end S6
