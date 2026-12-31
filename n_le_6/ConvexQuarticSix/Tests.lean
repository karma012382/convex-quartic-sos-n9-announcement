import ConvexQuarticSix.SphereMoment
import ConvexQuarticSix.MomentMatrix
import ConvexQuarticSix.PairForm
import ConvexQuarticSix.IntegerRows

/-! Eleven test quantities in six variables, each nonnegative for a convex tensor. -/

namespace SixTests

open SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2400000

set_option maxRecDepth 10000

abbrev I := Fin 6

abbrev X := E 6

abbrev H6 := Mat 6

abbrev Q6 := Form 6

def act (T : Q6) (H : H6) (x y : X) : ℝ :=
  ∑ k, ∑ l, H k l * T.f x y (ei k) (ei l)

def cube (T : Q6) (x : X) : X := fun i => T.f x x x (ei i)

def lin (T : Q6) (H : H6) : H6 := Matrix.of fun i j => act T H (ei i) (ei j)

def mul (H : H6) (x : X) : X := fun i => ∑ j, H i j * x j

def bil (H : H6) (x y : X) := ∑ i, x i * mul H y i

/-- Thirteen vector contractions of a tensor, a symmetric matrix and a point. -/
def basis (T : Q6) (H : H6) (x : X) : Fin 13 → X :=
  ![bil H x x • x, H.trace • x, mul H x,
    (bil H x x * poly T x) • x, T.f x x x (mul H x) • x,
    (poly T x * H.trace) • x, act T H x x • x,
    poly T x • mul H x, mul H (cube T x), bil H x x • cube T x,
    fun i => T.f x x (mul H x) (ei i), H.trace • cube T x, mul (lin T H) x]

def testvec (r : Fin 11) (T : Q6) (H : H6) (x : X) : X :=
  ∑ i, (vector r i : ℝ) • basis T H x i

def U4 (r : Fin 11) (T : Q6) (H : H6) (k l : I) : H6 := Matrix.of fun i j =>
  (vector r 0 : ℝ) * (∑ a, H i a * T.f (ei a) (ei j) (ei k) (ei l)) +
  (vector r 1 : ℝ) * (∑ a, H j a * T.f (ei i) (ei a) (ei k) (ei l)) +
  (vector r 2 : ℝ) * (∑ a, H k a * T.f (ei i) (ei j) (ei a) (ei l)) +
  (vector r 3 : ℝ) * (∑ a, H l a * T.f (ei i) (ei j) (ei k) (ei a)) +
  (vector r 4 : ℝ) * H.trace * T.f (ei i) (ei j) (ei k) (ei l)

def U2 (r : Fin 11) (T : Q6) (H : H6) : H6 :=
  (vector r 0 : ℝ) • H + (vector r 1 : ℝ) • lin T H

def upper (T : Q6) (A : H6) := (∑ i, ∑ j, A i j ^ 2) - T.T2 A A

def test (r : Fin 11) (T : Q6) (H : P 6 → H6) : ℝ :=
  ∑ s, if r = 8 then ∑ k, ∑ l, upper T (U4 r T (H s) k l)
    else if r = 9 then upper T (U2 r T (H s))
    else SphereMoment.sphere 6 (fun x => T.f x x (testvec r T (H s) x) (testvec r T (H s) x))

theorem test_pos (T : Q6) (hc : T.Conv) (hu : T.Normal 1) (H : P 6 → H6) (r : Fin 11) :
    0 ≤ test r T H := by
  have h (A : H6) : 0 ≤ upper T A := sub_nonneg.mpr (QuarticNormalization.general_hs_contraction T hc hu A).2
  refine sum_nonneg fun s _ => ?_
  split_ifs
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => h _
  · exact h _
  · exact SphereMoment.positive _ fun _ _ => hc _ _

end

end SixTests
