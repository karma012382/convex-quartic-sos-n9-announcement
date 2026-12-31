import ConvexQuarticSix.Moments4

/-! Sphere moments obtained by integration by parts, part 5 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w3322 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2 * (d c x)^2) = 69120 * (d y a)^3 * (d b c)^2 + 34560 * (d y a)^3 * d b b * d c c + 207360 * (d y a)^2 * d y b * d a b * d c c + 414720 * (d y a)^2 * d y b * d a c * d b c + 414720 * (d y a)^2 * d y c * d a b * d b c + 207360 * (d y a)^2 * d y c * d a c * d b b + 207360 * d y a * (d y b)^2 * (d a c)^2 + 103680 * d y a * (d y b)^2 * d a a * d c c + 829440 * d y a * d y b * d y c * d a b * d a c + 414720 * d y a * d y b * d y c * d a a * d b c + 207360 * d y a * (d y c)^2 * (d a b)^2 + 103680 * d y a * (d y c)^2 * d a a * d b b + 207360 * (d y b)^2 * d y c * d a a * d a c + 207360 * d y b * (d y c)^2 * d a a * d a b + 103680 * d y y * d y a * (d a b)^2 * d c c + 414720 * d y y * d y a * d a b * d a c * d b c + 103680 * d y y * d y a * (d a c)^2 * d b b + 103680 * d y y * d y a * d a a * (d b c)^2 + 51840 * d y y * d y a * d a a * d b b * d c c + 207360 * d y y * d y b * d a b * (d a c)^2 + 103680 * d y y * d y b * d a a * d a b * d c c + 207360 * d y y * d y b * d a a * d a c * d b c + 207360 * d y y * d y c * (d a b)^2 * d a c + 207360 * d y y * d y c * d a a * d a b * d b c + 103680 * d y y * d y c * d a a * d a c * d b b := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one b).form y).form y).form y).form a).form a).form a).form b).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2 * (d c x)^2) * 14 = (3 * d y b * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d b x * (d c x)^2)) + (3 * d a b * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x * (d c x)^2)) + (d b b * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d c x)^2)) + (2 * d c b * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * d b x * d c x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * d b x * (d c x)^2) = sphere 6 (fun x => (d a x)^3 * (d y x)^2 * (d c x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3221 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * d b x * (d c x)^2) = sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d c x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3221 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d c x)^2) = sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3320 y a c b] at e1
  have h3 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * d b x * d c x) = sphere 6 (fun x => (d y x)^3 * (d a x)^3 * d b x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w3311 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w3331 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * d c x) = 103680 * (d y a)^3 * d b b * d b c + 622080 * (d y a)^2 * d y b * d a b * d b c + 311040 * (d y a)^2 * d y b * d a c * d b b + 311040 * (d y a)^2 * d y c * d a b * d b b + 622080 * d y a * (d y b)^2 * d a b * d a c + 311040 * d y a * (d y b)^2 * d a a * d b c + 622080 * d y a * d y b * d y c * (d a b)^2 + 311040 * d y a * d y b * d y c * d a a * d b b + 103680 * (d y b)^3 * d a a * d a c + 311040 * (d y b)^2 * d y c * d a a * d a b + 311040 * d y y * d y a * (d a b)^2 * d b c + 311040 * d y y * d y a * d a b * d a c * d b b + 155520 * d y y * d y a * d a a * d b b * d b c + 311040 * d y y * d y b * (d a b)^2 * d a c + 311040 * d y y * d y b * d a a * d a b * d b c + 155520 * d y y * d y b * d a a * d a c * d b b + 103680 * d y y * d y c * (d a b)^3 + 155520 * d y y * d y c * d a a * d a b * d b b := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one c).form y).form y).form y).form a).form a).form a).form b).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * d c x) * 14 = (3 * d y c * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^3)) + (3 * d a c * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^3)) + (3 * d b c * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^3) = sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3320 a b y c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^3) = sphere 6 (fun x => (d y x)^3 * (d b x)^3 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3320 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) = sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3320 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4222 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2 * (d c x)^2) = 138240 * (d y a)^2 * (d y b)^2 * d c c + 552960 * (d y a)^2 * d y b * d y c * d b c + 138240 * (d y a)^2 * (d y c)^2 * d b b + 552960 * d y a * (d y b)^2 * d y c * d a c + 552960 * d y a * d y b * (d y c)^2 * d a b + 138240 * (d y b)^2 * (d y c)^2 * d a a + 138240 * d y y * (d y a)^2 * (d b c)^2 + 69120 * d y y * (d y a)^2 * d b b * d c c + 276480 * d y y * d y a * d y b * d a b * d c c + 552960 * d y y * d y a * d y b * d a c * d b c + 552960 * d y y * d y a * d y c * d a b * d b c + 276480 * d y y * d y a * d y c * d a c * d b b + 138240 * d y y * (d y b)^2 * (d a c)^2 + 69120 * d y y * (d y b)^2 * d a a * d c c + 552960 * d y y * d y b * d y c * d a b * d a c + 276480 * d y y * d y b * d y c * d a a * d b c + 138240 * d y y * (d y c)^2 * (d a b)^2 + 69120 * d y y * (d y c)^2 * d a a * d b b + 34560 * (d y y)^2 * (d a b)^2 * d c c + 138240 * (d y y)^2 * d a b * d a c * d b c + 34560 * (d y y)^2 * (d a c)^2 * d b b + 34560 * (d y y)^2 * d a a * (d b c)^2 + 17280 * (d y y)^2 * d a a * d b b * d c c := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one a).form y).form y).form y).form y).form a).form b).form b).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2 * (d c x)^2) * 14 = (4 * d y a * sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2 * (d c x)^2)) + (d a a * sphere 6 (fun x => (d y x)^4 * (d b x)^2 * (d c x)^2)) + (2 * d b a * sphere 6 (fun x => (d y x)^4 * d a x * d b x * (d c x)^2)) + (2 * d c a * sphere 6 (fun x => (d y x)^4 * d a x * (d b x)^2 * d c x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * d a x * (d b x)^2 * (d c x)^2) = sphere 6 (fun x => (d y x)^3 * (d b x)^2 * (d c x)^2 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3221 y b c a] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d b x)^2 * (d c x)^2) = sphere 6 (fun x => (d y x)^4 * (d b x)^2 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4220 y b c a] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * d a x * d b x * (d c x)^2) = sphere 6 (fun x => (d y x)^4 * (d c x)^2 * d a x * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4211 y c a b] at e1
  have h3 : sphere 6 (fun x => (d y x)^4 * d a x * (d b x)^2 * d c x) = sphere 6 (fun x => (d y x)^4 * (d b x)^2 * d a x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w4211 y b a c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4321 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * d c x) = 276480 * (d y a)^3 * d y b * d b c + 138240 * (d y a)^3 * d y c * d b b + 414720 * (d y a)^2 * (d y b)^2 * d a c + 829440 * (d y a)^2 * d y b * d y c * d a b + 414720 * d y a * (d y b)^2 * d y c * d a a + 414720 * d y y * (d y a)^2 * d a b * d b c + 207360 * d y y * (d y a)^2 * d a c * d b b + 829440 * d y y * d y a * d y b * d a b * d a c + 414720 * d y y * d y a * d y b * d a a * d b c + 414720 * d y y * d y a * d y c * (d a b)^2 + 207360 * d y y * d y a * d y c * d a a * d b b + 207360 * d y y * (d y b)^2 * d a a * d a c + 414720 * d y y * d y b * d y c * d a a * d a b + 103680 * (d y y)^2 * (d a b)^2 * d a c + 103680 * (d y y)^2 * d a a * d a b * d b c + 51840 * (d y y)^2 * d a a * d a c * d b b := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one c).form y).form y).form y).form y).form a).form a).form a).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * d c x) * 14 = (4 * d y c * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2)) + (3 * d a c * sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2)) + (2 * d b c * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) = sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3320 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4220 y a b c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4310 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4330 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) = 414720 * (d y a)^3 * d y b * d b b + 1244160 * (d y a)^2 * (d y b)^2 * d a b + 414720 * d y a * (d y b)^3 * d a a + 622080 * d y y * (d y a)^2 * d a b * d b b + 1244160 * d y y * d y a * d y b * (d a b)^2 + 622080 * d y y * d y a * d y b * d a a * d b b + 622080 * d y y * (d y b)^2 * d a a * d a b + 103680 * (d y y)^2 * (d a b)^3 + 155520 * (d y y)^2 * d a a * d a b * d b b := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one a).form y).form y).form y).form y).form a).form a).form b).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) * 14 = (4 * d y a * sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^3)) + (2 * d a a * sphere 6 (fun x => (d y x)^4 * d a x * (d b x)^3)) + (3 * d b a * sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^2 * (d b x)^3) = sphere 6 (fun x => (d y x)^3 * (d b x)^3 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3320 y b a c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * d a x * (d b x)^3) = sphere 6 (fun x => (d y x)^4 * (d b x)^3 * d a x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4310 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4220 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4411 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * d c x) = 138240 * (d y a)^4 * d b c + 552960 * (d y a)^3 * d y b * d a c + 552960 * (d y a)^3 * d y c * d a b + 829440 * (d y a)^2 * d y b * d y c * d a a + 829440 * d y y * (d y a)^2 * d a b * d a c + 414720 * d y y * (d y a)^2 * d a a * d b c + 829440 * d y y * d y a * d y b * d a a * d a c + 829440 * d y y * d y a * d y c * d a a * d a b + 207360 * d y y * d y b * d y c * (d a a)^2 + 207360 * (d y y)^2 * d a a * d a b * d a c + 51840 * (d y y)^2 * (d a a)^2 * d b c := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form a).form a).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * d c x) * 14 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d c x)) + (4 * d a b * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d c x)) + (d c b * sphere 6 (fun x => (d y x)^4 * (d a x)^4)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d c x) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4310 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d c x) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4310 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4) = sphere 6 (fun x => (d y x)^4 * (d a x)^4) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4400 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4420 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2) = 138240 * (d y a)^4 * d b b + 1105920 * (d y a)^3 * d y b * d a b + 829440 * (d y a)^2 * (d y b)^2 * d a a + 829440 * d y y * (d y a)^2 * (d a b)^2 + 414720 * d y y * (d y a)^2 * d a a * d b b + 1658880 * d y y * d y a * d y b * d a a * d a b + 207360 * d y y * (d y b)^2 * (d a a)^2 + 207360 * (d y y)^2 * d a a * (d a b)^2 + 51840 * (d y y)^2 * (d a a)^2 * d b b := by
  have e := parts (m:=4) (by decide) (((((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form a).form a).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2) * 14 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d b x)) + (4 * d a b * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x)) + (d b b * sphere 6 (fun x => (d y x)^4 * (d a x)^4)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d b x) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4310 a y b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4310 y a b c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4) = sphere 6 (fun x => (d y x)^4 * (d a x)^4) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4400 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (14:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
