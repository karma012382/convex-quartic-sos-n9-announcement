import ConvexQuarticSix.SphereParts

/-! Sphere moments obtained by integration by parts, part 1 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w0000 (y a b c : X) :
    sphere 6 (fun x => 1) = 464486400 := by
  rw [SphereMoment.constant]; norm_num [rise]

lemma w1100 (y a b c : X) :
    sphere 6 (fun x => d y x * d a x) = 77414400 * d y a := by
  have e := parts (m:=0) (by decide) (((Jet.one y).form a))
  have e1 : sphere 6 (fun x => d y x * d a x) * 6 = (d a y * sphere 6 (fun x => 1)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => 1) = sphere 6 (fun x => 1) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w0000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (6:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w2000 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2) = 77414400 * d y y := by
  have e := parts (m:=0) (by decide) (((Jet.one y).form y))
  have e1 : sphere 6 (fun x => (d y x)^2) * 6 = (d y y * sphere 6 (fun x => 1)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => 1) = sphere 6 (fun x => 1) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w0000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (6:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
