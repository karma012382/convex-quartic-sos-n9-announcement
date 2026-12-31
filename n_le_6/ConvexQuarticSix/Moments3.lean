import ConvexQuarticSix.Moments2

/-! Sphere moments obtained by integration by parts, part 3 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w2211 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2 * (d a x)^2 * d b x * d c x) = 1935360 * (d y a)^2 * d b c + 3870720 * d y a * d y b * d a c + 3870720 * d y a * d y c * d a b + 1935360 * d y b * d y c * d a a + 1935360 * d y y * d a b * d a c + 967680 * d y y * d a a * d b c := by
  have e := parts (m:=2) (by decide) (((((((Jet.one b).form y).form y).form a).form a).form c))
  have e1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2 * d b x * d c x) * 10 = (2 * d y b * sphere 6 (fun x => d y x * (d a x)^2 * d c x)) + (2 * d a b * sphere 6 (fun x => (d y x)^2 * d a x * d c x)) + (d c b * sphere 6 (fun x => (d y x)^2 * (d a x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => d y x * (d a x)^2 * d c x) = sphere 6 (fun x => (d a x)^2 * d y x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2110 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^2 * d a x * d c x) = sphere 6 (fun x => (d y x)^2 * d a x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w2110 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^2 * (d a x)^2) = sphere 6 (fun x => (d y x)^2 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w2200 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w2220 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2) = 1935360 * (d y a)^2 * d b b + 7741440 * d y a * d y b * d a b + 1935360 * (d y b)^2 * d a a + 1935360 * d y y * (d a b)^2 + 967680 * d y y * d a a * d b b := by
  have e := parts (m:=2) (by decide) (((((((Jet.one y).form y).form a).form a).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2) * 10 = (d y y * sphere 6 (fun x => (d a x)^2 * (d b x)^2)) + (2 * d a y * sphere 6 (fun x => d y x * d a x * (d b x)^2)) + (2 * d b y * sphere 6 (fun x => d y x * (d a x)^2 * d b x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d a x)^2 * (d b x)^2) = sphere 6 (fun x => (d a x)^2 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2200 a b y c] at e1
  have h1 : sphere 6 (fun x => d y x * d a x * (d b x)^2) = sphere 6 (fun x => (d b x)^2 * d y x * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w2110 b y a c] at e1
  have h2 : sphere 6 (fun x => d y x * (d a x)^2 * d b x) = sphere 6 (fun x => (d a x)^2 * d y x * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w2110 a y b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3210 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) = 5806080 * (d y a)^2 * d y b + 5806080 * d y y * d y a * d a b + 2903040 * d y y * d y b * d a a := by
  have e := parts (m:=2) (by decide) (((((((Jet.one b).form y).form y).form y).form a).form a))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) * 10 = (3 * d y b * sphere 6 (fun x => (d y x)^2 * (d a x)^2)) + (2 * d a b * sphere 6 (fun x => (d y x)^3 * d a x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^2) = sphere 6 (fun x => (d y x)^2 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2200 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * d a x) = sphere 6 (fun x => (d y x)^3 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3100 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3300 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3) = 5806080 * (d y a)^3 + 8709120 * d y y * d y a * d a a := by
  have e := parts (m:=2) (by decide) (((((((Jet.one y).form y).form y).form a).form a).form a))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3) * 10 = (2 * d y y * sphere 6 (fun x => d y x * (d a x)^3)) + (3 * d a y * sphere 6 (fun x => (d y x)^2 * (d a x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => d y x * (d a x)^3) = sphere 6 (fun x => (d a x)^3 * d y x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3100 a y b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2) = sphere 6 (fun x => (d y x)^2 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w2200 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4110 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * d a x * d b x) = 11612160 * d y y * d y a * d y b + 2903040 * (d y y)^2 * d a b := by
  have e := parts (m:=2) (by decide) (((((((Jet.one a).form y).form y).form y).form y).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * d a x * d b x) * 10 = (4 * d y a * sphere 6 (fun x => (d y x)^3 * d b x)) + (d b a * sphere 6 (fun x => (d y x)^4)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * d b x) = sphere 6 (fun x => (d y x)^3 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3100 y b a c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4) = sphere 6 (fun x => (d y x)^4) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4200 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^2) = 11612160 * d y y * (d y a)^2 + 2903040 * (d y y)^2 * d a a := by
  have e := parts (m:=2) (by decide) (((((((Jet.one a).form y).form y).form y).form y).form a))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2) * 10 = (4 * d y a * sphere 6 (fun x => (d y x)^3 * d a x)) + (d a a * sphere 6 (fun x => (d y x)^4)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * d a x) = sphere 6 (fun x => (d y x)^3 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3100 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4) = sphere 6 (fun x => (d y x)^4) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4000 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (10:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
