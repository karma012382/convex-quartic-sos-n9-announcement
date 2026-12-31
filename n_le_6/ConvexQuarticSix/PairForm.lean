import ConvexQuarticSix.MomentMatrix

/-! The bilinear form attached to a pair of matrices and its fourth-order evaluation. -/

namespace PairForm

open ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 1200000

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι κ : Type}

variable (T : QT V)

def B (x y : V) := T.f x x y y

lemma fourth (x y : V) :
    B T (x+y) (x+y) + B T (x-y) (x-y) =
      2 * (B T x x + B T y y + 6*B T x y) := by
  unfold B
  rw [T.two,T.swap y y x x,T.s23 x y x y]; ring

end

end PairForm
