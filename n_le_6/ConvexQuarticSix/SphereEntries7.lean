import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 7 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_7_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 0 = (2799360:ℝ) * z0 T y + (2280960:ℝ) * z1 T y + (414720:ℝ) * z3 T y + (1244160:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (17280:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (207360:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (69120:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (103680:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (25920:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (69120:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d b x)^4 * (d y x)^3 * (d a x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4330 b y a c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g69 T hu y,g72 T hu y,g82 T hu y,g80 T hu y,g98 T hu y,g18 T hu y,g15 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_7_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 1 = (10160640:ℝ) * z0 T y + (1935360:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (120960:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (322560:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (483840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d b x)^4 * (d a x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4310 b a y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g18 T hu y,g15 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_7_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 2 = (3386880:ℝ) * z0 T y + (6773760:ℝ) * z1 T y + (1935360:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (80640:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (645120:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (322560:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (161280:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (161280:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (40320:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d b x)^4 * (d y x)^2 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4220 b y a c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g69 T hu y,g72 T hu y,g82 T hu y,g80 T hu y,g18 T hu y,g15 T hu y]
    all_goals ring

lemma s_7_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 3 = (835920:ℝ) * z0 T y + (781920:ℝ) * z1 T y + (4320:ℝ) * z2 T y + (293760:ℝ) * z3 T y + (777600:ℝ) * z4 T y + (34560:ℝ) * z6 T y + (103680:ℝ) * z7 T y + (2880:ℝ) * z8 T y + (92160:ℝ) * z9 T y + (103680:ℝ) * z10 T y + (414720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (2880:ℝ) * ((d y a)^4 * (d b c)^4) + (8640:ℝ) * ((d y a)^4 * d b b * (d b c)^2 * d c c) + (1080:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (51840:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (12960:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (34560:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (51840:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (34560:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (51840:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (51840:ℝ) * ((d y a)^3 * d y c * d a c * d b b * (d b c)^2) + (12960:ℝ) * ((d y a)^3 * d y c * d a c * (d b b)^2 * d c c) + (12960:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (25920:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (25920:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (6480:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (34560:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (25920:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (103680:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (12960:ℝ) * ((d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) + (25920:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) + (6480:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) + (17280:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (11520:ℝ) * (d y a * (d y b)^3 * (d a c)^3 * d b c) + (4320:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (17280:ℝ) * (d y a * (d y b)^3 * d a a * d a c * d b c * d c c) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (17280:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (25920:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (17280:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (25920:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (11520:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (17280:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (17280:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (4320:ℝ) * (d y a * (d y c)^3 * d a a * d a c * (d b b)^2) + (25920:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (6480:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (34560:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (51840:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (25920:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) + (6480:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) + (4320:ℝ) * (d y y * (d y a)^2 * d a a * (d b c)^4) + (12960:ℝ) * (d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) + (1620:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (4320:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (51840:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (51840:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (25920:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (17280:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (6480:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (17280:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) + (17280:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (51840:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (25920:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (51840:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (4320:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (17280:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (25920:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (25920:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (6480:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a / 1:ℝ) * sphere 6 (fun x => (d b x)^4 * (d c x)^4 * (d y x)^3 * (d a x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4433 b c y a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g71 T hu y,g70 T hu y,g69 T hu y,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g77 T hu y,g76 T hu y,g79 T hu y,g78 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g97 T hu y,g93 T hu y,g92 T hu y,g100 T hu y,g101 T hu y,g98 T hu y,g99 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g115 T hu y,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g23 T hu y,g22 T hu y,g17 T hu y,g16 T hu y,g15 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y]
    all_goals ring

lemma s_7_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 4 = (641520:ℝ) * z0 T y + (933120:ℝ) * z1 T y + (298080:ℝ) * z3 T y + (1321920:ℝ) * z4 T y + (77760:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (51840:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (77760:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (77760:ℝ) * ((d y a)^3 * d y c * d a c * d b b * (d b c)^2) + (19440:ℝ) * ((d y a)^3 * d y c * d a c * (d b b)^2 * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (311040:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (38880:ℝ) * ((d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) + (77760:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) + (19440:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (25920:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (38880:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (51840:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (77760:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (77760:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (19440:ℝ) * (d y a * (d y c)^3 * d a a * d a c * (d b b)^2) + (25920:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (77760:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (77760:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (6480:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (25920:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (38880:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (38880:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (9720:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y c / 1:ℝ) * sphere 6 (fun x => (d b x)^4 * (d a x)^3 * (d c x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 b a c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g77 T hu y,g76 T hu y,g79 T hu y,g78 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g97 T hu y,g93 T hu y,g92 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g115 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y]
    all_goals ring

lemma s_7_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 5 = (3304800:ℝ) * z0 T y + (25920:ℝ) * z2 T y + (1347840:ℝ) * z3 T y + (207360:ℝ) * z6 T y + (622080:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (155520:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (38880:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (207360:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (311040:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (155520:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) + (38880:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) + (25920:ℝ) * (d y y * (d y a)^2 * d a a * (d b c)^4) + (77760:ℝ) * (d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) + (9720:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (25920:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (311040:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (311040:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (155520:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (103680:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (155520:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (38880:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (155520:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) + (103680:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (311040:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (311040:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (25920:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (103680:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (155520:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a / 1:ℝ) * sphere 6 (fun x => (d b x)^4 * (d c x)^4 * (d a x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4431 b c a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g23 T hu y,g22 T hu y,g17 T hu y,g16 T hu y,g15 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y]
    all_goals ring

lemma s_7_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 6 = (933120:ℝ) * z0 T y + (1866240:ℝ) * z1 T y + (138240:ℝ) * z3 T y + (2280960:ℝ) * z4 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (829440:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (414720:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (207360:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (829440:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (103680:ℝ) * ((d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) + (207360:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) + (138240:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (829440:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (414720:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (414720:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (414720:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (276480:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (414720:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (414720:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (103680:ℝ) * (d y a * (d y c)^3 * d a a * d a c * (d b b)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d y c)^2 / 1:ℝ) * sphere 6 (fun x => (d b x)^4 * (d a x)^3 * (d c x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 b a c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g95 T hu y,g94 T hu y,g96 T hu y,g97 T hu y,g93 T hu y,g92 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g115 T hu y]
    all_goals ring

lemma s_7_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 7 = (1101600:ℝ) * z0 T y + (2203200:ℝ) * z1 T y + (8640:ℝ) * z2 T y + (69120:ℝ) * z3 T y + (1140480:ℝ) * z4 T y + (69120:ℝ) * z6 T y + (17280:ℝ) * z8 T y + (276480:ℝ) * z9 T y + (207360:ℝ) * z10 T y + (414720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (17280:ℝ) * ((d y a)^4 * (d b c)^4) + (51840:ℝ) * ((d y a)^4 * d b b * (d b c)^2 * d c c) + (6480:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (207360:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (51840:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (138240:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (207360:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (138240:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (207360:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (207360:ℝ) * ((d y a)^3 * d y c * d a c * d b b * (d b c)^2) + (51840:ℝ) * ((d y a)^3 * d y c * d a c * (d b b)^2 * d c c) + (25920:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (12960:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (69120:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (207360:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (25920:ℝ) * ((d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) + (51840:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) + (12960:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) + (51840:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (12960:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (69120:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (103680:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (51840:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) + (12960:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) + (8640:ℝ) * (d y y * (d y a)^2 * d a a * (d b c)^4) + (25920:ℝ) * (d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) + (3240:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 / 1:ℝ) * sphere 6 (fun x => (d b x)^4 * (d c x)^4 * (d y x)^2 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4422 b c y a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g71 T hu y,g70 T hu y,g69 T hu y,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g77 T hu y,g76 T hu y,g79 T hu y,g78 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g97 T hu y,g93 T hu y,g92 T hu y,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g23 T hu y,g22 T hu y,g17 T hu y,g16 T hu y,g15 T hu y]
    all_goals ring

end

end S6
