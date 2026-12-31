import ConvexQuarticSix.Contraction

/-! Cubic test polynomials and their representation by a moment vector. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment ConvexQuartic

noncomputable section

set_option maxHeartbeats 2400000

set_option maxRecDepth 10000

def petal (a b x y : X) : Fin 13 → ℝ := ![
    (d a x * d y x ^ 2 / 6) * d b b ^ 2,
    (d a x * d y y / 6) * d b b ^ 2,
    (d a y * d y x / 6) * d b b ^ 2,
    (d a x * d y x ^ 2) * d b x ^ 4,
    (d a x * d y x) * (d b x * d b x * d b x * d b y),
    (d a x * d y y) * d b x ^ 4,
    d a x * (d b x * d b x * d b y * d b y),
    (d a y * d y x) * d b x ^ 4,
    d a y * (d b x * d b x * d b x * d b y),
    d y x ^ 2 * (d b x * d b x * d b x * d b a),
    d y x * (d b x * d b x * d b y * d b a),
    d y y * (d b x * d b x * d b x * d b a),
    d b a * d b x * d b y * d b y]

def pairS (T : Q6) (y : X) (i j : Fin 13) := E T (fun a b c =>
  sphere 6 fun x => d a x ^ 2 * petal a b x y i * petal a c x y j)

lemma psym (T : Q6) (y : X) (i j : Fin 13) : pairS T y i j = pairS T y j i := by
  unfold pairS; rw [es23]
  apply congrArg (E T); funext a b c; apply congrArg (sphere 6); funext x;ring

lemma rankMul (x y : X) : mul (rankOne y) x = d y x • y := by
  funext i
  simp only [mul,rankOne,Matrix.of_apply,d,Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]; ring

lemma rankBil (x y : X) : bil (rankOne y) x x = d y x ^ 2 := by
  rw [bil,rankMul]
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,mul_left_comm (x _) (d y x)]
  rw [show (∑ i, x i * y i) = d y x from dc x y,sq]

lemma rankAct (T : Q6) (y x z : X) : act T (rankOne y) x z = T.f x z y y := by
  rw [QT.expand34];rfl

lemma rankTr (y : X) : (rankOne y).trace = d y y := rfl

lemma coord (T : Q6) (x y z a : X) : d a (fun i => T.f x y z (ei i)) = T.f x y z a := by
  have e : a = ∑ i, a i • ei i := by
    funext i; simp [Finset.sum_apply,ei,Pi.single_apply]
  conv_rhs => rw [e,QT.sum4]
  simp only [d,QT.smul4]

lemma coord2 (T : Q6) (x y a : X) : d a (mul (lin T (rankOne y)) x) = T.f a x y y := by
  simp only [d,mul,lin,Matrix.of_apply,rankAct]
  conv_rhs => rw [QT.expand12]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold ei; ring

lemma dcube (T : Q6) (a x : X) : d a (cube T x) = T.f x x x a := coord T x x x a

theorem represent (T : Q6) (hu : T.Normal 1) (a x y : X) (i : Fin 13) :
    d a (basis T (rankOne y) x i) = A T (fun b => petal a b x y i) := by
  fin_cases i <;>
    simp only [basis,petal,Matrix.cons_val,Fin.zero_eta,Fin.reduceFinMk,rankBil,rankMul,rankTr,rankAct,
      dcube,coord2,coord,dr,QT.smul4,avl,A4,A0 T hu,Ad,poly] <;> try rw [QT.smul3]
  all_goals ring

end

end S6
