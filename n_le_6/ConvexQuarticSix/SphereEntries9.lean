import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 9 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_9_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 0 = (2799360:ℝ) * z0 T y + (829440:ℝ) * z1 T y + (103680:ℝ) * z2 T y + (1244160:ℝ) * z3 T y + (1244160:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (69120:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (69120:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (103680:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (207360:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (17280:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (25920:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d y x)^4 * (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4330 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g98 T hu y,g18 T hu y,g28 T hu y,g24 T hu y,g44 T hu y,g9 T hu y,g3 T hu y]
    all_goals ring

lemma s_9_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 1 = (8709120:ℝ) * z0 T y + (483840:ℝ) * z2 T y + (2903040:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (241920:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (483840:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (241920:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (241920:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (80640:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (120960:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g18 T hu y,g28 T hu y,g24 T hu y,g44 T hu y,g9 T hu y,g3 T hu y]
    all_goals ring

lemma s_9_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 2 = (2177280:ℝ) * z0 T y + (1935360:ℝ) * z1 T y + (1451520:ℝ) * z3 T y + (2903040:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (241920:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (483840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (80640:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (241920:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (241920:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (120960:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d y x)^3 * (d b x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 y b a c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g98 T hu y,g18 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_9_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 3 = (835920:ℝ) * z0 T y + (354240:ℝ) * z1 T y + (36720:ℝ) * z2 T y + (475200:ℝ) * z3 T y + (544320:ℝ) * z4 T y + (12960:ℝ) * z5 T y + (86400:ℝ) * z6 T y + (259200:ℝ) * z7 T y + (2880:ℝ) * z8 T y + (92160:ℝ) * z9 T y + (103680:ℝ) * z10 T y + (414720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (17280:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (4320:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (11520:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (17280:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (12960:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (25920:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (17280:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (4320:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (25920:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (34560:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (34560:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (17280:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (11520:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (17280:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (25920:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (34560:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (34560:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (17280:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (2880:ℝ) * ((d y c)^4 * (d a b)^4) + (4320:ℝ) * ((d y c)^4 * d a a * (d a b)^2 * d b b) + (25920:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (6480:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (17280:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (25920:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (12960:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (51840:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (25920:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (6480:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (51840:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (103680:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (51840:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (51840:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (17280:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (25920:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (25920:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (17280:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (6480:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (25920:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (51840:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (103680:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (17280:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (51840:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (51840:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (25920:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (8640:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (51840:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (25920:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (25920:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (12960:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (25920:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (1080:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (12960:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (12960:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (6480:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (4320:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (6480:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (1620:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (4320:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (6480:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d a b / 1:ℝ) * sphere 6 (fun x => (d y x)^4 * (d c x)^4 * (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4433 y c a b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g77 T hu y,g76 T hu y,g82 T hu y,g83 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g137 T hu y,g136 T hu y,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

lemma s_9_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 4 = (699840:ℝ) * z0 T y + (622080:ℝ) * z1 T y + (19440:ℝ) * z2 T y + (388800:ℝ) * z3 T y + (699840:ℝ) * z4 T y + (116640:ℝ) * z6 T y + (233280:ℝ) * z7 T y + (12960:ℝ) * z8 T y + (259200:ℝ) * z9 T y + (233280:ℝ) * z10 T y + (699840:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (12960:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (19440:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (116640:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (116640:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (58320:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (116640:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (58320:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (116640:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (116640:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (116640:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (58320:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (116640:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (466560:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (116640:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (116640:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (58320:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (116640:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (116640:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (58320:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (12960:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (19440:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (116640:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (58320:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (116640:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (116640:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (116640:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (58320:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (12960:ℝ) * ((d y c)^4 * (d a b)^4) + (19440:ℝ) * ((d y c)^4 * d a a * (d a b)^2 * d b b) + (58320:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (116640:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (58320:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (58320:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (19440:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (29160:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (58320:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (116640:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (19440:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (58320:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (58320:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (29160:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (19440:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (116640:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (58320:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (58320:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (29160:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (58320:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^3 * (d c x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3333 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g77 T hu y,g76 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g137 T hu y,g136 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y]
    all_goals ring

lemma s_9_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 5 = (2799360:ℝ) * z0 T y + (194400:ℝ) * z2 T y + (1270080:ℝ) * z3 T y + (77760:ℝ) * z5 T y + (259200:ℝ) * z6 T y + (777600:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (77760:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (19440:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (51840:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (77760:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (38880:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (311040:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (77760:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (77760:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (19440:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (311040:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (155520:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (51840:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (77760:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (77760:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (51840:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (19440:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (77760:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (155520:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (51840:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (155520:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (155520:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (77760:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (25920:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (155520:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (77760:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (77760:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (38880:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (77760:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (6480:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (77760:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (77760:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (38880:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (25920:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (38880:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (9720:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (25920:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (38880:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d b x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

lemma s_9_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 6 = (933120:ℝ) * z0 T y + (1866240:ℝ) * z1 T y + (34560:ℝ) * z2 T y + (207360:ℝ) * z3 T y + (829440:ℝ) * z4 T y + (207360:ℝ) * z6 T y + (69120:ℝ) * z8 T y + (829440:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (829440:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (207360:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (103680:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (207360:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (829440:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (414720:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (414720:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (207360:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (103680:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (414720:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (414720:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (207360:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (69120:ℝ) * ((d y c)^4 * (d a b)^4) + (103680:ℝ) * ((d y c)^4 * d a a * (d a b)^2 * d b b) + (34560:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (207360:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (103680:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (103680:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (51840:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (103680:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y c)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d y x)^2 * (d c x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3322 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g95 T hu y,g94 T hu y,g96 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g137 T hu y,g136 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y]
    all_goals ring

lemma s_9_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 7 = (641520:ℝ) * z0 T y + (648000:ℝ) * z1 T y + (531360:ℝ) * z3 T y + (1166400:ℝ) * z4 T y + (51840:ℝ) * z6 T y + (233280:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (77760:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (19440:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (51840:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (77760:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (38880:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (155520:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (155520:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (155520:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (25920:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (6480:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (38880:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (51840:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (51840:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (25920:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (77760:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (19440:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (51840:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (77760:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (19440:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (155520:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (77760:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (38880:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (9720:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (77760:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (77760:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (77760:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (25920:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (38880:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d y x)^3 * (d b x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 c y b a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g77 T hu y,g76 T hu y,g82 T hu y,g83 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y]
    all_goals ring

lemma s_9_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 8 = (466560:ℝ) * z0 T y + (725760:ℝ) * z1 T y + (449280:ℝ) * z3 T y + (1451520:ℝ) * z4 T y + (207360:ℝ) * z7 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (1451520:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (69120:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (103680:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (414720:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (207360:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (414720:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (829440:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (207360:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (207360:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (103680:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (103680:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (207360:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (103680:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (103680:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (34560:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (51840:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d y x)^2 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3322 b c y a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g77 T hu y,g76 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y]
    all_goals ring

lemma s_9_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 9 = (641520:ℝ) * z0 T y + (233280:ℝ) * z1 T y + (45360:ℝ) * z2 T y + (544320:ℝ) * z3 T y + (544320:ℝ) * z4 T y + (38880:ℝ) * z5 T y + (181440:ℝ) * z6 T y + (622080:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (77760:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (77760:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (51840:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (51840:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (51840:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (25920:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (155520:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (77760:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (51840:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (25920:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (25920:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (38880:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (77760:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (77760:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (155520:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (77760:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (77760:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (38880:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (77760:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (77760:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (77760:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (38880:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (77760:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (77760:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (38880:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (19440:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (38880:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (19440:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (19440:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (6480:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (9720:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d y x)^4 * (d b x)^3 * (d c x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 y b c a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g83 T hu y,g90 T hu y,g89 T hu y,g96 T hu y,g100 T hu y,g105 T hu y,g106 T hu y,g112 T hu y,g113 T hu y,g117 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g128 T hu y,g134 T hu y,g133 T hu y,g21 T hu y,g20 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g48 T hu y,g49 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g55 T hu y,g54 T hu y,g67 T hu y,g68 T hu y,g64 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

end

end S6
