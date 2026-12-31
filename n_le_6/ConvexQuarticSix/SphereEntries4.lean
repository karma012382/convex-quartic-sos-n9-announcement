import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 4 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_4_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 0 = (2799360:ℝ) * z0 T y + (2280960:ℝ) * z1 T y + (414720:ℝ) * z3 T y + (1244160:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (69120:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (207360:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (17280:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (69120:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (25920:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d y x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4330 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g80 T hu y,g98 T hu y,g118 T hu y,g28 T hu y,g24 T hu y,g44 T hu y,g42 T hu y]
    all_goals ring

lemma s_4_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 1 = (10160640:ℝ) * z0 T y + (1935360:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (483840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (483840:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (120960:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4310 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g28 T hu y,g24 T hu y,g44 T hu y,g42 T hu y]
    all_goals ring

lemma s_4_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 2 = (2177280:ℝ) * z0 T y + (2903040:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (2903040:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (241920:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (483840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (241920:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (241920:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (80640:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (120960:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g80 T hu y,g98 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_4_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 3 = (835920:ℝ) * z0 T y + (781920:ℝ) * z1 T y + (4320:ℝ) * z2 T y + (293760:ℝ) * z3 T y + (777600:ℝ) * z4 T y + (34560:ℝ) * z6 T y + (103680:ℝ) * z7 T y + (2880:ℝ) * z8 T y + (92160:ℝ) * z9 T y + (103680:ℝ) * z10 T y + (414720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (17280:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (4320:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (11520:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (17280:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (12960:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (25920:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (25920:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (6480:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (17280:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (25920:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (51840:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (34560:ℝ) * (d y a * (d y b)^3 * (d a c)^3 * d b c) + (12960:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (51840:ℝ) * (d y a * (d y b)^3 * d a a * d a c * d b c * d c c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (34560:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (17280:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (25920:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (2880:ℝ) * ((d y b)^4 * (d a c)^4) + (8640:ℝ) * ((d y b)^4 * d a a * (d a c)^2 * d c c) + (1080:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (34560:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (51840:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (51840:ℝ) * ((d y b)^3 * d y c * d a a * (d a c)^2 * d b c) + (12960:ℝ) * ((d y b)^3 * d y c * (d a a)^2 * d b c * d c c) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (25920:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (103680:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (25920:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (12960:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (6480:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) + (11520:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (17280:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (17280:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (4320:ℝ) * (d y b * (d y c)^3 * (d a a)^2 * d b b * d b c) + (4320:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (51840:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (51840:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (25920:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (17280:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (6480:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (17280:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) + (25920:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (34560:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (4320:ℝ) * (d y y * (d y b)^2 * (d a c)^4 * d b b) + (6480:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (51840:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (25920:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) + (12960:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) + (6480:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) + (1620:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) + (17280:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (51840:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (17280:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (25920:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (51840:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (25920:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (25920:ℝ) * (d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) + (4320:ℝ) * (d y y * d y b * d y c * (d a a)^2 * (d b c)^3) + (6480:ℝ) * (d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d c x)^4 * (d y x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4433 a c y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g100 T hu y,g101 T hu y,g98 T hu y,g99 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g120 T hu y,g119 T hu y,g118 T hu y,g124 T hu y,g122 T hu y,g123 T hu y,g121 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g131 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y,g48 T hu y,g49 T hu y,g50 T hu y,g44 T hu y,g45 T hu y,g47 T hu y,g46 T hu y,g43 T hu y,g42 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g56 T hu y,g52 T hu y,g51 T hu y]
    all_goals ring

lemma s_4_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 4 = (641520:ℝ) * z0 T y + (933120:ℝ) * z1 T y + (298080:ℝ) * z3 T y + (1321920:ℝ) * z4 T y + (77760:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (77760:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (25920:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (38880:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (51840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (51840:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (77760:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (77760:ℝ) * ((d y b)^3 * d y c * d a a * (d a c)^2 * d b c) + (19440:ℝ) * ((d y b)^3 * d y c * (d a a)^2 * d b c * d c c) + (155520:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (77760:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (311040:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (77760:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (38880:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (19440:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) + (51840:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (77760:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (77760:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (19440:ℝ) * (d y b * (d y c)^3 * (d a a)^2 * d b b * d b c) + (25920:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (77760:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (25920:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (38880:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (77760:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (38880:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (38880:ℝ) * (d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) + (6480:ℝ) * (d y y * d y b * d y c * (d a a)^2 * (d b c)^3) + (9720:ℝ) * (d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d y c / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^3 * (d c x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g124 T hu y,g122 T hu y,g123 T hu y,g121 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g131 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g56 T hu y,g52 T hu y,g51 T hu y]
    all_goals ring

end

end S6
