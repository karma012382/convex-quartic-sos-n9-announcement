import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 2 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_2_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 0 = (8709120:ℝ) * z0 T y + (5806080:ℝ) * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (161280:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (241920:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d b b)^2 * (d c c)^2 / 36:ℝ) * sphere 6 (fun x => (d y x)^3 * (d a x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3300 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g69 T hu y,g15 T hu y]
    all_goals ring

lemma s_2_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 1 = (29030400:ℝ) * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (806400:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * (d b b)^2 * (d c c)^2 / 36:ℝ) * sphere 6 (fun x => (d a x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3100 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g15 T hu y]
    all_goals ring

lemma s_2_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 2 = (9676800:ℝ) * z0 T y + (19353600:ℝ) * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (537600:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (268800:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 * (d b b)^2 * (d c c)^2 / 36:ℝ) * sphere 6 (fun x => (d y x)^2 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2200 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g69 T hu y,g15 T hu y]
    all_goals ring

end

end S6
