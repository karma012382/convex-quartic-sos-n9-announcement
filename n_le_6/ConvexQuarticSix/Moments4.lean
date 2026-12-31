import ConvexQuarticSix.Moments3

/-! Sphere moments obtained by integration by parts, part 4 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w2222 (y a b c : X) :
    sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2 * (d c x)^2) = 322560 * (d y a)^2 * (d b c)^2 + 161280 * (d y a)^2 * d b b * d c c + 645120 * d y a * d y b * d a b * d c c + 1290240 * d y a * d y b * d a c * d b c + 1290240 * d y a * d y c * d a b * d b c + 645120 * d y a * d y c * d a c * d b b + 322560 * (d y b)^2 * (d a c)^2 + 161280 * (d y b)^2 * d a a * d c c + 1290240 * d y b * d y c * d a b * d a c + 645120 * d y b * d y c * d a a * d b c + 322560 * (d y c)^2 * (d a b)^2 + 161280 * (d y c)^2 * d a a * d b b + 161280 * d y y * (d a b)^2 * d c c + 645120 * d y y * d a b * d a c * d b c + 161280 * d y y * (d a c)^2 * d b b + 161280 * d y y * d a a * (d b c)^2 + 80640 * d y y * d a a * d b b * d c c := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one y).form y).form a).form a).form b).form b).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2 * (d c x)^2) * 12 = (d y y * sphere 6 (fun x => (d a x)^2 * (d b x)^2 * (d c x)^2)) + (2 * d a y * sphere 6 (fun x => d y x * d a x * (d b x)^2 * (d c x)^2)) + (2 * d b y * sphere 6 (fun x => d y x * (d a x)^2 * d b x * (d c x)^2)) + (2 * d c y * sphere 6 (fun x => d y x * (d a x)^2 * (d b x)^2 * d c x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d a x)^2 * (d b x)^2 * (d c x)^2) = sphere 6 (fun x => (d a x)^2 * (d b x)^2 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2220 a b c y] at e1
  have h1 : sphere 6 (fun x => d y x * d a x * (d b x)^2 * (d c x)^2) = sphere 6 (fun x => (d b x)^2 * (d c x)^2 * d y x * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w2211 b c y a] at e1
  have h2 : sphere 6 (fun x => d y x * (d a x)^2 * d b x * (d c x)^2) = sphere 6 (fun x => (d a x)^2 * (d c x)^2 * d y x * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w2211 a c y b] at e1
  have h3 : sphere 6 (fun x => d y x * (d a x)^2 * (d b x)^2 * d c x) = sphere 6 (fun x => (d a x)^2 * (d b x)^2 * d y x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w2211 a b y c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3221 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^2 * d c x) = 967680 * (d y a)^2 * d y b * d b c + 483840 * (d y a)^2 * d y c * d b b + 967680 * d y a * (d y b)^2 * d a c + 1935360 * d y a * d y b * d y c * d a b + 483840 * (d y b)^2 * d y c * d a a + 967680 * d y y * d y a * d a b * d b c + 483840 * d y y * d y a * d a c * d b b + 967680 * d y y * d y b * d a b * d a c + 483840 * d y y * d y b * d a a * d b c + 483840 * d y y * d y c * (d a b)^2 + 241920 * d y y * d y c * d a a * d b b := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one c).form y).form y).form y).form a).form a).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^2 * d c x) * 12 = (3 * d y c * sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2)) + (2 * d a c * sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2)) + (2 * d b c * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2) = sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w2220 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2) = sphere 6 (fun x => (d y x)^3 * (d b x)^2 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3210 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) = sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3210 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3311 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3 * d b x * d c x) = 483840 * (d y a)^3 * d b c + 1451520 * (d y a)^2 * d y b * d a c + 1451520 * (d y a)^2 * d y c * d a b + 1451520 * d y a * d y b * d y c * d a a + 1451520 * d y y * d y a * d a b * d a c + 725760 * d y y * d y a * d a a * d b c + 725760 * d y y * d y b * d a a * d a c + 725760 * d y y * d y c * d a a * d a b := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one b).form y).form y).form y).form a).form a).form a).form c))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * d b x * d c x) * 12 = (3 * d y b * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d c x)) + (3 * d a b * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x)) + (d c b * sphere 6 (fun x => (d y x)^3 * (d a x)^3)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d c x) = sphere 6 (fun x => (d a x)^3 * (d y x)^2 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3210 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x) = sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3210 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^3) = sphere 6 (fun x => (d y x)^3 * (d a x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3300 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3320 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) = 483840 * (d y a)^3 * d b b + 2903040 * (d y a)^2 * d y b * d a b + 1451520 * d y a * (d y b)^2 * d a a + 1451520 * d y y * d y a * (d a b)^2 + 725760 * d y y * d y a * d a a * d b b + 1451520 * d y y * d y b * d a a * d a b := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one b).form y).form y).form y).form a).form a).form a).form b))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) * 12 = (3 * d y b * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d b x)) + (3 * d a b * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x)) + (d b b * sphere 6 (fun x => (d y x)^3 * (d a x)^3)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d b x) = sphere 6 (fun x => (d a x)^3 * (d y x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3210 a y b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) = sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3210 y a b c] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^3) = sphere 6 (fun x => (d y x)^3 * (d a x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3300 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4211 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^2 * d b x * d c x) = 1935360 * (d y a)^2 * d y b * d y c + 967680 * d y y * (d y a)^2 * d b c + 1935360 * d y y * d y a * d y b * d a c + 1935360 * d y y * d y a * d y c * d a b + 967680 * d y y * d y b * d y c * d a a + 483840 * (d y y)^2 * d a b * d a c + 241920 * (d y y)^2 * d a a * d b c := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * d b x * d c x) * 12 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x)) + (2 * d a b * sphere 6 (fun x => (d y x)^4 * d a x * d c x)) + (d c b * sphere 6 (fun x => (d y x)^4 * (d a x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x) = sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3210 y a c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * d a x * d c x) = sphere 6 (fun x => (d y x)^4 * d a x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4110 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4200 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4220 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) = 1935360 * (d y a)^2 * (d y b)^2 + 967680 * d y y * (d y a)^2 * d b b + 3870720 * d y y * d y a * d y b * d a b + 967680 * d y y * (d y b)^2 * d a a + 483840 * (d y y)^2 * (d a b)^2 + 241920 * (d y y)^2 * d a a * d b b := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one a).form y).form y).form y).form y).form a).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) * 12 = (4 * d y a * sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2)) + (d a a * sphere 6 (fun x => (d y x)^4 * (d b x)^2)) + (2 * d b a * sphere 6 (fun x => (d y x)^4 * d a x * d b x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2) = sphere 6 (fun x => (d y x)^3 * (d b x)^2 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3210 y b a c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d b x)^2) = sphere 6 (fun x => (d y x)^4 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4200 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * d a x * d b x) = sphere 6 (fun x => (d y x)^4 * d a x * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4110 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4310 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) = 1935360 * (d y a)^3 * d y b + 2903040 * d y y * (d y a)^2 * d a b + 2903040 * d y y * d y a * d y b * d a a + 725760 * (d y y)^2 * d a a * d a b := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form a))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) * 12 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^3)) + (3 * d a b * sphere 6 (fun x => (d y x)^4 * (d a x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^3) = sphere 6 (fun x => (d y x)^3 * (d a x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3300 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4200 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4400 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4) = 1935360 * (d y a)^4 + 5806080 * d y y * (d y a)^2 * d a a + 725760 * (d y y)^2 * (d a a)^2 := by
  have e := parts (m:=3) (by decide) (((((((((Jet.one y).form y).form y).form y).form a).form a).form a).form a))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4) * 12 = (3 * d y y * sphere 6 (fun x => (d y x)^2 * (d a x)^4)) + (4 * d a y * sphere 6 (fun x => (d y x)^3 * (d a x)^3)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^4) = sphere 6 (fun x => (d a x)^4 * (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4200 a y b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3) = sphere 6 (fun x => (d y x)^3 * (d a x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3300 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (12:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
