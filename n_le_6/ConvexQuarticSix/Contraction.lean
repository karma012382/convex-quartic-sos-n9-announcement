import ConvexQuarticSix.PolarRule

/-! Sums of matrix products and the elimination of repeated indices. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxRecDepth 8000

set_option maxHeartbeats 2000000

abbrev Tri := X → X → X → ℝ

def E (T : Q6) (f : Tri) : ℝ := A T fun a => A T fun b => A T fun c => f a b c

lemma ea (T : Q6) (f g : Tri) : E T (fun a b c => f a b c + g a b c) = E T f + E T g := by
  simp only [E,avadd]

lemma es (T : Q6) (f g : Tri) : E T (fun a b c => f a b c - g a b c) = E T f - E T g := by
  simp only [E,avsub]

lemma el (T : Q6) (r : ℝ) (f : Tri) : E T (fun a b c => r * f a b c) = r * E T f := by
  simp only [E,avl]

lemma et (T : Q6) {ι : Type} [Fintype ι] (f : X → X → X → ι → ℝ) :
    E T (fun a b c => ∑ i, f a b c i) = ∑ i, E T (fun a b c => f a b c i) := by
  simp only [E,avsum]

lemma es12 (T : Q6) (f : Tri) : E T f = E T (fun a b c => f b a c) := by
  exact Ac T (A T) (fun a b => A T fun c => f a b c)

lemma es23 (T : Q6) (f : Tri) : E T f = E T (fun a b c => f a c b) := by
  apply congrArg (A T)
  funext a
  exact Ac T (A T) (f a)

lemma exch (T : Q6) (L : D) (f : X → X → X → X → ℝ) :
    E T (fun a b c => L (fun x => f x a b c)) = L (fun x => E T (f x)) := by
  unfold E
  have e (g : X → X → ℝ) : A T (fun a => L (fun x => g a x)) =
      L (fun x => A T (fun a => g a x)) := Ac T L g
  simp only [e]

lemma eliminate (T : Q6) (hu : T.Normal 1) (F : X → X → ℝ) (p q : X → X → X) :
    E T (fun a b c => F a b * (d c c * d c (p a b) * d c (q a b))) =
    (1/6:ℝ) * E T (fun a b c => (F a b * d (p a b) (q a b)) * d c c ^ 2) := by
  unfold E
  simp only [avl,A2 T hu,A0 T hu,avr]
  ring

lemma e0 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) =
      216 * norm4 y := by
  have eq : d y y ^ 2 = norm4 y := by simp [d,norm4,sq]
  simp only [E,avl,avr,A0 T hu,eq]
  ring

lemma e1 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2) =
      36 * poly T y := by
  simp only [E,avl,avr,A0 T hu,dc y,Ad,poly]
  ring

end

end S6
