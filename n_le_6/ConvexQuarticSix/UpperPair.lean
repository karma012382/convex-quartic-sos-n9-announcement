import ConvexQuarticSix.Entry

/-! Pairings that involve the two upper test vectors. -/

set_option linter.unusedVariables false

namespace S6

open SixTests SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2400000

set_option maxRecDepth 10000

def B (T : Q6) (F G : H6) := (∑ i, ∑ j, F i j * G i j) - T.T2 F G

lemma bswap (T : Q6) (F G : H6) : B T F G = B T G F := by
  rw [B,B,T.T2_comm]
  exact congrArg (fun x => x - T.T2 G F) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _)

lemma bsum {ι : Type} [Fintype ι] (T : Q6) (F : ι → H6) (w : ι → ℤ) (G : H6) :
    B T (∑ i, (w i:ℝ) • F i) G = ∑ i, (w i:ℝ)*B T (F i) G := by
  simp only [B,QT.T2,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,sum_mul,
    mul_sub,mul_sum,sum_sub_distrib]
  apply congrArg₂ (·-·)
  · simp_rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset ι))]
    simp only [mul_assoc]
  · simp only [← mul_sum]
    simp_rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset ι))]
    simp only [mul_sum,mul_assoc]

lemma upper_sum {ι : Type} [Fintype ι] (T : Q6) (F : ι → H6) (w : ι → ℤ) :
    upper T (∑ i, (w i:ℝ) • F i) = ∑ i, ∑ j, ((w i:ℝ)* w j)*B T (F i) (F j) := by
  simp only [upper,sq]
  change B T _ _ = _
  rw [bsum]
  refine sum_congr rfl fun i _ => ?_
  rw [bswap,bsum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [bswap,mul_assoc]

structure Slot where
  h : X → ℝ
  p : X → X
  q : X → X

def entry (f : Slot) (b : X) (i j : I) := f.h b * f.p b i * f.q b j

def make (T : Q6) (f : Slot) : H6 := Matrix.of fun i j =>
  A T (fun b => entry f b i j)

def comp (a p q r s : X) :=
  (d a a)^2 / 6 * (d p r * d q s) - d a p * d a q * d a r * d a s

lemma comp_avg (T : Q6) (hu : T.Normal 1) (p q r s : X) :
    A T (fun a => comp a p q r s) = d p r * d q s - T.f p q r s := by
  simp only [comp,div_eq_mul_inv,avsub,avr,A0 T hu,A4];ring

lemma uv (T : Q6) (f g : Slot) (b c : X) :
    (∑ i, ∑ j, entry f b i j * entry g c i j) =
      f.h b * g.h c * (d (f.p b) (g.p c) * d (f.q b) (g.q c)) := by
  rw [d,d,sum_mul_sum]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold entry;ring

lemma tv (T : Q6) (f g : Slot) (b c : X) :
    (∑ i, ∑ j, entry f b i j * ∑ k, ∑ l, entry g c k l *
      T.f (ei i) (ei j) (ei k) (ei l)) = f.h b * g.h c * T.f (f.p b) (f.q b) (g.p c) (g.q c) := by
  conv_rhs => rw [QT.expand12,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [QT.expand34]
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold entry ei;ring

lemma bb (T : Q6) (hu : T.Normal 1) (f g : Slot) :
    B T (make T f) (make T g) =
      E T (fun a b c => f.h b * g.h c * comp a (f.p b) (f.q b) (g.p c) (g.q c)) := by
  rw [es12 T,es23 T]
  unfold E
  simp only [avl,comp_avg T hu,mul_sub,← uv T f g,← tv T f g]
  simp only [B,make,Matrix.of_apply,QT.T2,ei,avsub,avsum,avl,avr]

end

end S6
