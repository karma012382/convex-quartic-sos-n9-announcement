import ConvexQuarticSix.Moments6

/-! Sphere moments obtained by integration by parts, part 7 of 8. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma w4433 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * (d c x)^3) = 2880 * (d y a)^4 * (d b c)^3 + 4320 * (d y a)^4 * d b b * d b c * d c c + 34560 * (d y a)^3 * d y b * d a b * d b c * d c c + 34560 * (d y a)^3 * d y b * d a c * (d b c)^2 + 17280 * (d y a)^3 * d y b * d a c * d b b * d c c + 34560 * (d y a)^3 * d y c * d a b * (d b c)^2 + 17280 * (d y a)^3 * d y c * d a b * d b b * d c c + 34560 * (d y a)^3 * d y c * d a c * d b b * d b c + 51840 * (d y a)^2 * (d y b)^2 * d a b * d a c * d c c + 51840 * (d y a)^2 * (d y b)^2 * (d a c)^2 * d b c + 25920 * (d y a)^2 * (d y b)^2 * d a a * d b c * d c c + 51840 * (d y a)^2 * d y b * d y c * (d a b)^2 * d c c + 207360 * (d y a)^2 * d y b * d y c * d a b * d a c * d b c + 51840 * (d y a)^2 * d y b * d y c * (d a c)^2 * d b b + 51840 * (d y a)^2 * d y b * d y c * d a a * (d b c)^2 + 25920 * (d y a)^2 * d y b * d y c * d a a * d b b * d c c + 51840 * (d y a)^2 * (d y c)^2 * (d a b)^2 * d b c + 51840 * (d y a)^2 * (d y c)^2 * d a b * d a c * d b b + 25920 * (d y a)^2 * (d y c)^2 * d a a * d b b * d b c + 11520 * d y a * (d y b)^3 * (d a c)^3 + 17280 * d y a * (d y b)^3 * d a a * d a c * d c c + 103680 * d y a * (d y b)^2 * d y c * d a b * (d a c)^2 + 51840 * d y a * (d y b)^2 * d y c * d a a * d a b * d c c + 103680 * d y a * (d y b)^2 * d y c * d a a * d a c * d b c + 103680 * d y a * d y b * (d y c)^2 * (d a b)^2 * d a c + 103680 * d y a * d y b * (d y c)^2 * d a a * d a b * d b c + 51840 * d y a * d y b * (d y c)^2 * d a a * d a c * d b b + 11520 * d y a * (d y c)^3 * (d a b)^3 + 17280 * d y a * (d y c)^3 * d a a * d a b * d b b + 17280 * (d y b)^3 * d y c * d a a * (d a c)^2 + 4320 * (d y b)^3 * d y c * (d a a)^2 * d c c + 51840 * (d y b)^2 * (d y c)^2 * d a a * d a b * d a c + 12960 * (d y b)^2 * (d y c)^2 * (d a a)^2 * d b c + 17280 * d y b * (d y c)^3 * d a a * (d a b)^2 + 4320 * d y b * (d y c)^3 * (d a a)^2 * d b b + 25920 * d y y * (d y a)^2 * (d a b)^2 * d b c * d c c + 51840 * d y y * (d y a)^2 * d a b * d a c * (d b c)^2 + 25920 * d y y * (d y a)^2 * d a b * d a c * d b b * d c c + 25920 * d y y * (d y a)^2 * (d a c)^2 * d b b * d b c + 8640 * d y y * (d y a)^2 * d a a * (d b c)^3 + 12960 * d y y * (d y a)^2 * d a a * d b b * d b c * d c c + 51840 * d y y * d y a * d y b * (d a b)^2 * d a c * d c c + 103680 * d y y * d y a * d y b * d a b * (d a c)^2 * d b c + 17280 * d y y * d y a * d y b * (d a c)^3 * d b b + 51840 * d y y * d y a * d y b * d a a * d a b * d b c * d c c + 51840 * d y y * d y a * d y b * d a a * d a c * (d b c)^2 + 25920 * d y y * d y a * d y b * d a a * d a c * d b b * d c c + 17280 * d y y * d y a * d y c * (d a b)^3 * d c c + 103680 * d y y * d y a * d y c * (d a b)^2 * d a c * d b c + 51840 * d y y * d y a * d y c * d a b * (d a c)^2 * d b b + 51840 * d y y * d y a * d y c * d a a * d a b * (d b c)^2 + 25920 * d y y * d y a * d y c * d a a * d a b * d b b * d c c + 51840 * d y y * d y a * d y c * d a a * d a c * d b b * d b c + 17280 * d y y * (d y b)^2 * d a b * (d a c)^3 + 25920 * d y y * (d y b)^2 * d a a * d a b * d a c * d c c + 25920 * d y y * (d y b)^2 * d a a * (d a c)^2 * d b c + 6480 * d y y * (d y b)^2 * (d a a)^2 * d b c * d c c + 51840 * d y y * d y b * d y c * (d a b)^2 * (d a c)^2 + 25920 * d y y * d y b * d y c * d a a * (d a b)^2 * d c c + 103680 * d y y * d y b * d y c * d a a * d a b * d a c * d b c + 25920 * d y y * d y b * d y c * d a a * (d a c)^2 * d b b + 12960 * d y y * d y b * d y c * (d a a)^2 * (d b c)^2 + 6480 * d y y * d y b * d y c * (d a a)^2 * d b b * d c c + 17280 * d y y * (d y c)^2 * (d a b)^3 * d a c + 25920 * d y y * (d y c)^2 * d a a * (d a b)^2 * d b c + 25920 * d y y * (d y c)^2 * d a a * d a b * d a c * d b b + 6480 * d y y * (d y c)^2 * (d a a)^2 * d b b * d b c + 4320 * (d y y)^2 * (d a b)^3 * d a c * d c c + 12960 * (d y y)^2 * (d a b)^2 * (d a c)^2 * d b c + 4320 * (d y y)^2 * d a b * (d a c)^3 * d b b + 6480 * (d y y)^2 * d a a * (d a b)^2 * d b c * d c c + 12960 * (d y y)^2 * d a a * d a b * d a c * (d b c)^2 + 6480 * (d y y)^2 * d a a * d a b * d a c * d b b * d c c + 6480 * (d y y)^2 * d a a * (d a c)^2 * d b b * d b c + 1080 * (d y y)^2 * (d a a)^2 * (d b c)^3 + 1620 * (d y y)^2 * (d a a)^2 * d b b * d b c * d c c := by
  have e := parts (m:=6) (by decide) (((((((((((((((Jet.one b).form y).form y).form y).form y).form a).form a).form a).form a).form b).form b).form c).form c).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * (d c x)^3) * 18 = (4 * d y b * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^2 * (d c x)^3)) + (4 * d a b * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * (d c x)^3)) + (2 * d b b * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * (d c x)^3)) + (3 * d c b * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2 * (d c x)^2)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^2 * (d c x)^3) = sphere 6 (fun x => (d a x)^4 * (d y x)^3 * (d c x)^3 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4332 a y c b] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^2 * (d c x)^3) = sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d c x)^3 * (d b x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4332 y a c b] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * d b x * (d c x)^3) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d c x)^3 * d b x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4431 y a c b] at e1
  have h3 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2 * (d c x)^2) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^2 * (d c x)^2) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w4422 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (18:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

lemma w4442 (y a b c : X) :
    sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4 * (d c x)^2) = 5760 * (d y a)^4 * d b b * (d b c)^2 + 1440 * (d y a)^4 * (d b b)^2 * d c c + 46080 * (d y a)^3 * d y b * d a b * (d b c)^2 + 23040 * (d y a)^3 * d y b * d a b * d b b * d c c + 46080 * (d y a)^3 * d y b * d a c * d b b * d b c + 46080 * (d y a)^3 * d y c * d a b * d b b * d b c + 11520 * (d y a)^3 * d y c * d a c * (d b b)^2 + 34560 * (d y a)^2 * (d y b)^2 * (d a b)^2 * d c c + 138240 * (d y a)^2 * (d y b)^2 * d a b * d a c * d b c + 34560 * (d y a)^2 * (d y b)^2 * (d a c)^2 * d b b + 34560 * (d y a)^2 * (d y b)^2 * d a a * (d b c)^2 + 17280 * (d y a)^2 * (d y b)^2 * d a a * d b b * d c c + 138240 * (d y a)^2 * d y b * d y c * (d a b)^2 * d b c + 138240 * (d y a)^2 * d y b * d y c * d a b * d a c * d b b + 69120 * (d y a)^2 * d y b * d y c * d a a * d b b * d b c + 34560 * (d y a)^2 * (d y c)^2 * (d a b)^2 * d b b + 8640 * (d y a)^2 * (d y c)^2 * d a a * (d b b)^2 + 46080 * d y a * (d y b)^3 * d a b * (d a c)^2 + 23040 * d y a * (d y b)^3 * d a a * d a b * d c c + 46080 * d y a * (d y b)^3 * d a a * d a c * d b c + 138240 * d y a * (d y b)^2 * d y c * (d a b)^2 * d a c + 138240 * d y a * (d y b)^2 * d y c * d a a * d a b * d b c + 69120 * d y a * (d y b)^2 * d y c * d a a * d a c * d b b + 46080 * d y a * d y b * (d y c)^2 * (d a b)^3 + 69120 * d y a * d y b * (d y c)^2 * d a a * d a b * d b b + 5760 * (d y b)^4 * d a a * (d a c)^2 + 1440 * (d y b)^4 * (d a a)^2 * d c c + 46080 * (d y b)^3 * d y c * d a a * d a b * d a c + 11520 * (d y b)^3 * d y c * (d a a)^2 * d b c + 34560 * (d y b)^2 * (d y c)^2 * d a a * (d a b)^2 + 8640 * (d y b)^2 * (d y c)^2 * (d a a)^2 * d b b + 34560 * d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 + 17280 * d y y * (d y a)^2 * (d a b)^2 * d b b * d c c + 69120 * d y y * (d y a)^2 * d a b * d a c * d b b * d b c + 8640 * d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 + 17280 * d y y * (d y a)^2 * d a a * d b b * (d b c)^2 + 4320 * d y y * (d y a)^2 * d a a * (d b b)^2 * d c c + 23040 * d y y * d y a * d y b * (d a b)^3 * d c c + 138240 * d y y * d y a * d y b * (d a b)^2 * d a c * d b c + 69120 * d y y * d y a * d y b * d a b * (d a c)^2 * d b b + 69120 * d y y * d y a * d y b * d a a * d a b * (d b c)^2 + 34560 * d y y * d y a * d y b * d a a * d a b * d b b * d c c + 69120 * d y y * d y a * d y b * d a a * d a c * d b b * d b c + 46080 * d y y * d y a * d y c * (d a b)^3 * d b c + 69120 * d y y * d y a * d y c * (d a b)^2 * d a c * d b b + 69120 * d y y * d y a * d y c * d a a * d a b * d b b * d b c + 17280 * d y y * d y a * d y c * d a a * d a c * (d b b)^2 + 34560 * d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 + 17280 * d y y * (d y b)^2 * d a a * (d a b)^2 * d c c + 69120 * d y y * (d y b)^2 * d a a * d a b * d a c * d b c + 17280 * d y y * (d y b)^2 * d a a * (d a c)^2 * d b b + 8640 * d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 + 4320 * d y y * (d y b)^2 * (d a a)^2 * d b b * d c c + 46080 * d y y * d y b * d y c * (d a b)^3 * d a c + 69120 * d y y * d y b * d y c * d a a * (d a b)^2 * d b c + 69120 * d y y * d y b * d y c * d a a * d a b * d a c * d b b + 17280 * d y y * d y b * d y c * (d a a)^2 * d b b * d b c + 5760 * d y y * (d y c)^2 * (d a b)^4 + 17280 * d y y * (d y c)^2 * d a a * (d a b)^2 * d b b + 2160 * d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 + 1440 * (d y y)^2 * (d a b)^4 * d c c + 11520 * (d y y)^2 * (d a b)^3 * d a c * d b c + 8640 * (d y y)^2 * (d a b)^2 * (d a c)^2 * d b b + 8640 * (d y y)^2 * d a a * (d a b)^2 * (d b c)^2 + 4320 * (d y y)^2 * d a a * (d a b)^2 * d b b * d c c + 17280 * (d y y)^2 * d a a * d a b * d a c * d b b * d b c + 2160 * (d y y)^2 * d a a * (d a c)^2 * (d b b)^2 + 2160 * (d y y)^2 * (d a a)^2 * d b b * (d b c)^2 + 540 * (d y y)^2 * (d a a)^2 * (d b b)^2 * d c c := by
  have e := parts (m:=6) (by decide) (((((((((((((((Jet.one c).form y).form y).form y).form y).form a).form a).form a).form a).form b).form b).form b).form b).form c))
  have e1 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4 * (d c x)^2) * 18 = (4 * d y c * sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^4 * d c x)) + (4 * d a c * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^4 * d c x)) + (4 * d b c * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * d c x)) + (d c c * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4)) := by
    rw [mul_comm]
    norm_num at e
    conv_rhs => simp only [← avl,← avadd]
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (fun z => _ * z)
      apply congrArg (sphere 6); funext x; ring
    · apply congrArg (sphere 6); funext x; ring
  have h0 : sphere 6 (fun x => (d y x)^3 * (d a x)^4 * (d b x)^4 * d c x) = sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d y x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h0,w4431 a b y c] at e1
  have h1 : sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^4 * d c x) = sphere 6 (fun x => (d y x)^4 * (d b x)^4 * (d a x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h1,w4431 y b a c] at e1
  have h2 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * d c x) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^3 * d c x) := by apply congrArg (sphere 6); funext x; ring
  rw [h2,w4431 y a b c] at e1
  have h3 : sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4) = sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4) := by apply congrArg (sphere 6); funext x; ring
  rw [h3,w4440 y a b c] at e1
  try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b] at e1
  apply mul_right_cancel₀ (show (18:ℝ) ≠ 0 by norm_num)
  rw [e1]
  <;> ring

end

end S6
