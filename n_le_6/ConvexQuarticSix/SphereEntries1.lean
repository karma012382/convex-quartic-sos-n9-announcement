import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 1 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 1 0 = (29030400:ℝ) * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (80640:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d b b)^2 * (d c c)^2 / 36:ℝ) * sphere 6 (fun x => (d a x)^4 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4200 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g15 T hu y,g0 T hu y]
    all_goals ring

lemma s_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 1 1 = (174182400:ℝ) * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (806400:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 * (d b b)^2 * (d c c)^2 / 36:ℝ) * sphere 6 (fun x => (d a x)^4)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4000 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g0 T hu y]
    all_goals ring

end

end S6
