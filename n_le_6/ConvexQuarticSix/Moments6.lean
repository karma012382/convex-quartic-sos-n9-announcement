import ConvexQuarticSix.Moments5

/-! Sphere moments obtained by integration by parts, part 6 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w3333 (y a b c : X) :
    sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * (d c x)^3) = 12960 * (d y a)^3 * (d b c)^3 + 19440 * (d y a)^3 * d b b * d b c * d c c + 116640 * (d y a)^2 * d y b * d a b * d b c * d c c + 116640 * (d y a)^2 * d y b * d a c * (d b c)^2 + 58320 * (d y a)^2 * d y b * d a c * d b b * d c c + 116640 * (d y a)^2 * d y c * d a b * (d b c)^2 + 58320 * (d y a)^2 * d y c * d a b * d b b * d c c + 116640 * (d y a)^2 * d y c * d a c * d b b * d b c + 116640 * d y a * (d y b)^2 * d a b * d a c * d c c + 116640 * d y a * (d y b)^2 * (d a c)^2 * d b c + 58320 * d y a * (d y b)^2 * d a a * d b c * d c c + 116640 * d y a * d y b * d y c * (d a b)^2 * d c c + 466560 * d y a * d y b * d y c * d a b * d a c * d b c + 116640 * d y a * d y b * d y c * (d a c)^2 * d b b + 116640 * d y a * d y b * d y c * d a a * (d b c)^2 + 58320 * d y a * d y b * d y c * d a a * d b b * d c c + 116640 * d y a * (d y c)^2 * (d a b)^2 * d b c + 116640 * d y a * (d y c)^2 * d a b * d a c * d b b + 58320 * d y a * (d y c)^2 * d a a * d b b * d b c + 12960 * (d y b)^3 * (d a c)^3 + 19440 * (d y b)^3 * d a a * d a c * d c c + 116640 * (d y b)^2 * d y c * d a b * (d a c)^2 + 58320 * (d y b)^2 * d y c * d a a * d a b * d c c + 116640 * (d y b)^2 * d y c * d a a * d a c * d b c + 116640 * d y b * (d y c)^2 * (d a b)^2 * d a c + 116640 * d y b * (d y c)^2 * d a a * d a b * d b c + 58320 * d y b * (d y c)^2 * d a a * d a c * d b b + 12960 * (d y c)^3 * (d a b)^3 + 19440 * (d y c)^3 * d a a * d a b * d b b + 58320 * d y y * d y a * (d a b)^2 * d b c * d c c + 116640 * d y y * d y a * d a b * d a c * (d b c)^2 + 58320 * d y y * d y a * d a b * d a c * d b b * d c c + 58320 * d y y * d y a * (d a c)^2 * d b b * d b c + 19440 * d y y * d y a * d a a * (d b c)^3 + 29160 * d y y * d y a * d a a * d b b * d b c * d c c + 58320 * d y y * d y b * (d a b)^2 * d a c * d c c + 116640 * d y y * d y b * d a b * (d a c)^2 * d b c + 19440 * d y y * d y b * (d a c)^3 * d b b + 58320 * d y y * d y b * d a a * d a b * d b c * d c c + 58320 * d y y * d y b * d a a * d a c * (d b c)^2 + 29160 * d y y * d y b * d a a * d a c * d b b * d c c + 19440 * d y y * d y c * (d a b)^3 * d c c + 116640 * d y y * d y c * (d a b)^2 * d a c * d b c + 58320 * d y y * d y c * d a b * (d a c)^2 * d b b + 58320 * d y y * d y c * d a a * d a b * (d b c)^2 + 29160 * d y y * d y c * d a a * d a b * d b b * d c c + 58320 * d y y * d y c * d a a * d a c * d b b * d b c := by
  have e := parts (m:=5) (by decide) (((((((((((((Jet.one y).form y).form y).form a).form a).form a).form b).form b).form b).form c).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * (d c x)^3) * 16 = (2 * d y y * sphere 6 (fun x => d y x * (d a x)^3 * (d b x)^3 * (d c x)^3)) + (3 * d a y * sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^3 * (d c x)^3)) + (3 * d b y * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^2 * (d c x)^3)) + (3 * d c y * sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^3 * (d c x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => d y x * (d a x)^3 * (d b x)^3 * (d c x)^3) = sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d c x)^3 * d y x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3331 a b c y] at e1
  have h1 : sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^3 * (d c x)^3) = sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d y x)^2 * (d a x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w3322 b c y a] at e1
  have h2 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^2 * (d c x)^3) = sphere 6 (fun x => (d a x)^3 * (d c x)^3 * (d y x)^2 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w3322 a c y b] at e1
  have h3 : sphere 6 (fun x => (d y x)^2 * (d a x)^3 * (d b x)^3 * (d c x)^2) = sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d y x)^2 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w3322 a b y c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4332 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3 * (d c x)^2) = 51840 * (d y a)^3 * d y b * (d b c)^2 + 25920 * (d y a)^3 * d y b * d b b * d c c + 51840 * (d y a)^3 * d y c * d b b * d b c + 77760 * (d y a)^2 * (d y b)^2 * d a b * d c c + 155520 * (d y a)^2 * (d y b)^2 * d a c * d b c + 311040 * (d y a)^2 * d y b * d y c * d a b * d b c + 155520 * (d y a)^2 * d y b * d y c * d a c * d b b + 77760 * (d y a)^2 * (d y c)^2 * d a b * d b b + 51840 * d y a * (d y b)^3 * (d a c)^2 + 25920 * d y a * (d y b)^3 * d a a * d c c + 311040 * d y a * (d y b)^2 * d y c * d a b * d a c + 155520 * d y a * (d y b)^2 * d y c * d a a * d b c + 155520 * d y a * d y b * (d y c)^2 * (d a b)^2 + 77760 * d y a * d y b * (d y c)^2 * d a a * d b b + 51840 * (d y b)^3 * d y c * d a a * d a c + 77760 * (d y b)^2 * (d y c)^2 * d a a * d a b + 77760 * d y y * (d y a)^2 * d a b * (d b c)^2 + 38880 * d y y * (d y a)^2 * d a b * d b b * d c c + 77760 * d y y * (d y a)^2 * d a c * d b b * d b c + 77760 * d y y * d y a * d y b * (d a b)^2 * d c c + 311040 * d y y * d y a * d y b * d a b * d a c * d b c + 77760 * d y y * d y a * d y b * (d a c)^2 * d b b + 77760 * d y y * d y a * d y b * d a a * (d b c)^2 + 38880 * d y y * d y a * d y b * d a a * d b b * d c c + 155520 * d y y * d y a * d y c * (d a b)^2 * d b c + 155520 * d y y * d y a * d y c * d a b * d a c * d b b + 77760 * d y y * d y a * d y c * d a a * d b b * d b c + 77760 * d y y * (d y b)^2 * d a b * (d a c)^2 + 38880 * d y y * (d y b)^2 * d a a * d a b * d c c + 77760 * d y y * (d y b)^2 * d a a * d a c * d b c + 155520 * d y y * d y b * d y c * (d a b)^2 * d a c + 155520 * d y y * d y b * d y c * d a a * d a b * d b c + 77760 * d y y * d y b * d y c * d a a * d a c * d b b + 25920 * d y y * (d y c)^2 * (d a b)^3 + 38880 * d y y * (d y c)^2 * d a a * d a b * d b b + 6480 * (d y y)^2 * (d a b)^3 * d c c + 38880 * (d y y)^2 * (d a b)^2 * d a c * d b c + 19440 * (d y y)^2 * d a b * (d a c)^2 * d b b + 19440 * (d y y)^2 * d a a * d a b * (d b c)^2 + 9720 * (d y y)^2 * d a a * d a b * d b b * d c c + 19440 * (d y y)^2 * d a a * d a c * d b b * d b c := by
  have e := parts (m:=5) (by decide) (((((((((((((Jet.one c).form y).form y).form y).form y).form a).form a).form a).form b).form b).form b).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3 * (d c x)^2) * 16 = (4 * d y c * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * d c x)) + (3 * d a c * sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^3 * d c x)) + (3 * d b c * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * d c x)) + (d c c * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * d c x) = sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w3331 y a b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^2 * (d b x)^3 * d c x) = sphere 6 (fun x => (d y x)^4 * (d b x)^3 * (d a x)^2 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4321 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * d c x) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4321 y a b c] at e1
  have h3 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w4330 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4422 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2 * (d c x)^2) = 17280 * (d y a)^4 * (d b c)^2 + 8640 * (d y a)^4 * d b b * d c c + 69120 * (d y a)^3 * d y b * d a b * d c c + 138240 * (d y a)^3 * d y b * d a c * d b c + 138240 * (d y a)^3 * d y c * d a b * d b c + 69120 * (d y a)^3 * d y c * d a c * d b b + 103680 * (d y a)^2 * (d y b)^2 * (d a c)^2 + 51840 * (d y a)^2 * (d y b)^2 * d a a * d c c + 414720 * (d y a)^2 * d y b * d y c * d a b * d a c + 207360 * (d y a)^2 * d y b * d y c * d a a * d b c + 103680 * (d y a)^2 * (d y c)^2 * (d a b)^2 + 51840 * (d y a)^2 * (d y c)^2 * d a a * d b b + 207360 * d y a * (d y b)^2 * d y c * d a a * d a c + 207360 * d y a * d y b * (d y c)^2 * d a a * d a b + 25920 * (d y b)^2 * (d y c)^2 * (d a a)^2 + 51840 * d y y * (d y a)^2 * (d a b)^2 * d c c + 207360 * d y y * (d y a)^2 * d a b * d a c * d b c + 51840 * d y y * (d y a)^2 * (d a c)^2 * d b b + 51840 * d y y * (d y a)^2 * d a a * (d b c)^2 + 25920 * d y y * (d y a)^2 * d a a * d b b * d c c + 207360 * d y y * d y a * d y b * d a b * (d a c)^2 + 103680 * d y y * d y a * d y b * d a a * d a b * d c c + 207360 * d y y * d y a * d y b * d a a * d a c * d b c + 207360 * d y y * d y a * d y c * (d a b)^2 * d a c + 207360 * d y y * d y a * d y c * d a a * d a b * d b c + 103680 * d y y * d y a * d y c * d a a * d a c * d b b + 51840 * d y y * (d y b)^2 * d a a * (d a c)^2 + 12960 * d y y * (d y b)^2 * (d a a)^2 * d c c + 207360 * d y y * d y b * d y c * d a a * d a b * d a c + 51840 * d y y * d y b * d y c * (d a a)^2 * d b c + 51840 * d y y * (d y c)^2 * d a a * (d a b)^2 + 12960 * d y y * (d y c)^2 * (d a a)^2 * d b b + 25920 * (d y y)^2 * (d a b)^2 * (d a c)^2 + 12960 * (d y y)^2 * d a a * (d a b)^2 * d c c + 51840 * (d y y)^2 * d a a * d a b * d a c * d b c + 12960 * (d y y)^2 * d a a * (d a c)^2 * d b b + 6480 * (d y y)^2 * (d a a)^2 * (d b c)^2 + 3240 * (d y y)^2 * (d a a)^2 * d b b * d c c := by
  have e := parts (m:=5) (by decide) (((((((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form a).form a).form b).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2 * (d c x)^2) * 16 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d b x * (d c x)^2)) + (4 * d a b * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x * (d c x)^2)) + (d b b * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d c x)^2)) + (2 * d c b * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * d c x)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * d b x * (d c x)^2) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * (d c x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4321 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * d b x * (d c x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d c x)^2 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4321 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d c x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4420 y a c b] at e1
  have h3 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * d c x) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w4411 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4431 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * d c x) = 25920 * (d y a)^4 * d b b * d b c + 207360 * (d y a)^3 * d y b * d a b * d b c + 103680 * (d y a)^3 * d y b * d a c * d b b + 103680 * (d y a)^3 * d y c * d a b * d b b + 311040 * (d y a)^2 * (d y b)^2 * d a b * d a c + 155520 * (d y a)^2 * (d y b)^2 * d a a * d b c + 311040 * (d y a)^2 * d y b * d y c * (d a b)^2 + 155520 * (d y a)^2 * d y b * d y c * d a a * d b b + 103680 * d y a * (d y b)^3 * d a a * d a c + 311040 * d y a * (d y b)^2 * d y c * d a a * d a b + 25920 * (d y b)^3 * d y c * (d a a)^2 + 155520 * d y y * (d y a)^2 * (d a b)^2 * d b c + 155520 * d y y * (d y a)^2 * d a b * d a c * d b b + 77760 * d y y * (d y a)^2 * d a a * d b b * d b c + 311040 * d y y * d y a * d y b * (d a b)^2 * d a c + 311040 * d y y * d y a * d y b * d a a * d a b * d b c + 155520 * d y y * d y a * d y b * d a a * d a c * d b b + 103680 * d y y * d y a * d y c * (d a b)^3 + 155520 * d y y * d y a * d y c * d a a * d a b * d b b + 155520 * d y y * (d y b)^2 * d a a * d a b * d a c + 38880 * d y y * (d y b)^2 * (d a a)^2 * d b c + 155520 * d y y * d y b * d y c * d a a * (d a b)^2 + 38880 * d y y * d y b * d y c * (d a a)^2 * d b b + 25920 * (d y y)^2 * (d a b)^3 * d a c + 38880 * (d y y)^2 * d a a * (d a b)^2 * d b c + 38880 * (d y y)^2 * d a a * d a b * d a c * d b b + 9720 * (d y y)^2 * (d a a)^2 * d b b * d b c := by
  have e := parts (m:=5) (by decide) (((((((((((((Jet.one c).form y).form y).form y).form y).form a).form a).form a).form a).form b).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * d c x) * 16 = (4 * d y c * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^3)) + (4 * d a c * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3)) + (3 * d b c * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^3) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * (d b x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4330 a y b c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4330 y a b c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4420 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4440 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4) = 25920 * (d y a)^4 * (d b b)^2 + 414720 * (d y a)^3 * d y b * d a b * d b b + 622080 * (d y a)^2 * (d y b)^2 * (d a b)^2 + 311040 * (d y a)^2 * (d y b)^2 * d a a * d b b + 414720 * d y a * (d y b)^3 * d a a * d a b + 25920 * (d y b)^4 * (d a a)^2 + 311040 * d y y * (d y a)^2 * (d a b)^2 * d b b + 77760 * d y y * (d y a)^2 * d a a * (d b b)^2 + 414720 * d y y * d y a * d y b * (d a b)^3 + 622080 * d y y * d y a * d y b * d a a * d a b * d b b + 311040 * d y y * (d y b)^2 * d a a * (d a b)^2 + 77760 * d y y * (d y b)^2 * (d a a)^2 * d b b + 25920 * (d y y)^2 * (d a b)^4 + 77760 * (d y y)^2 * d a a * (d a b)^2 * d b b + 9720 * (d y y)^2 * (d a a)^2 * (d b b)^2 := by
  have e := parts (m:=5) (by decide) (((((((((((((Jet.one y).form y).form y).form y).form a).form a).form a).form a).form b).form b).form b).form b))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4) * 16 = (3 * d y y * sphere 6 (fun x => (d y x)^2 * (d a x)^4 * (d b x)^4)) + (4 * d a y * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^4)) + (4 * d b y * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^3)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^2 * (d a x)^4 * (d b x)^4) = sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d y x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4420 a b y c] at e1
  have h1 : sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^4) = sphere 6 (fun x => (d b x)^4 * (d y x)^3 * (d a x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4330 b y a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^3) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * (d b x)^3) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4330 a y b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (16:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
