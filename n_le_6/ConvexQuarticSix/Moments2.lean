import ConvexQuarticSix.Moments1

/-! Sphere moments obtained by integration by parts, part 2 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w2110 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2 * d a x * d b x) = 19353600 * d y a * d y b + 9676800 * d y y * d a b := by
  have e := parts (m:=1) (by decide) (((((Jet.one a).form y).form y).form b))
  have e1 : sphere 6 (fun x => (d y x)^2 * d a x * d b x) * 8 = (2 * d y a * sphere 6 (fun x => d y x * d b x)) + (d b a * sphere 6 (fun x => (d y x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => d y x * d b x) = sphere 6 (fun x => d y x * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w1100 y b a c] at e1
  have h1 : sphere 6 (fun x => (d y x)^2) = sphere 6 (fun x => (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w2000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (8:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w2200 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2 * (d a x)^2) = 19353600 * (d y a)^2 + 9676800 * d y y * d a a := by
  have e := parts (m:=1) (by decide) (((((Jet.one y).form y).form a).form a))
  have e1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2) * 8 = (d y y * sphere 6 (fun x => (d a x)^2)) + (2 * d a y * sphere 6 (fun x => d y x * d a x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d a x)^2) = sphere 6 (fun x => (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2000 a y b c] at e1
  have h1 : sphere 6 (fun x => d y x * d a x) = sphere 6 (fun x => d y x * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w1100 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (8:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3100 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * d a x) = 29030400 * d y y * d y a := by
  have e := parts (m:=1) (by decide) (((((Jet.one a).form y).form y).form y))
  have e1 : sphere 6 (fun x => (d y x)^3 * d a x) * 8 = (3 * d y a * sphere 6 (fun x => (d y x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2) = sphere 6 (fun x => (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (8:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4000 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4) = 29030400 * (d y y)^2 := by
  have e := parts (m:=1) (by decide) (((((Jet.one y).form y).form y).form y))
  have e1 : sphere 6 (fun x => (d y x)^4) * 8 = (3 * d y y * sphere 6 (fun x => (d y x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2) = sphere 6 (fun x => (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (8:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
