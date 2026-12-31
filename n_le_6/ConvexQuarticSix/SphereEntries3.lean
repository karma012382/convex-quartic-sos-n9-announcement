import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 3 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_3_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 0 = (3304800:ℝ) * z0 T y + (1140480:ℝ) * z1 T y + (25920:ℝ) * z2 T y + (414720:ℝ) * z3 T y + (622080:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (4320:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (69120:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (69120:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (4320:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (51840:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (12960:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (69120:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (51840:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (12960:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) + (4320:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (12960:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (1620:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4440 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g69 T hu y,g72 T hu y,g82 T hu y,g80 T hu y,g98 T hu y,g118 T hu y,g18 T hu y,g15 T hu y,g28 T hu y,g24 T hu y,g44 T hu y,g42 T hu y,g9 T hu y,g3 T hu y,g0 T hu y]
    all_goals ring

lemma s_3_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 1 = (10160640:ℝ) * z0 T y + (138240:ℝ) * z2 T y + (1105920:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (138240:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (34560:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (184320:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (276480:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (138240:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (34560:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) + (23040:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (69120:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (8640:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4420 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g18 T hu y,g15 T hu y,g28 T hu y,g24 T hu y,g44 T hu y,g42 T hu y,g9 T hu y,g3 T hu y,g0 T hu y]
    all_goals ring

lemma s_3_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 2 = (2799360:ℝ) * z0 T y + (2280960:ℝ) * z1 T y + (414720:ℝ) * z3 T y + (1244160:ℝ) * z4 T y := by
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

lemma s_3_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 3 = (997272:ℝ) * z0 T y + (469152:ℝ) * z1 T y + (19440:ℝ) * z2 T y + (311040:ℝ) * z3 T y + (466560:ℝ) * z4 T y + (5184:ℝ) * z5 T y + (41472:ℝ) * z6 T y + (124416:ℝ) * z7 T y + (1728:ℝ) * z8 T y + (55296:ℝ) * z9 T y + (62208:ℝ) * z10 T y + (248832:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (576:ℝ) * ((d y a)^4 * (d b c)^4) + (1728:ℝ) * ((d y a)^4 * d b b * (d b c)^2 * d c c) + (216:ℝ) * ((d y a)^4 * (d b b)^2 * (d c c)^2) + (13824:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (3456:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (9216:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (13824:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (9216:ℝ) * ((d y a)^3 * d y c * d a b * (d b c)^3) + (13824:ℝ) * ((d y a)^3 * d y c * d a b * d b b * d b c * d c c) + (13824:ℝ) * ((d y a)^3 * d y c * d a c * d b b * (d b c)^2) + (3456:ℝ) * ((d y a)^3 * d y c * d a c * (d b b)^2 * d c c) + (5184:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (41472:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (20736:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (10368:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (10368:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (2592:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (41472:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (82944:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (41472:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (41472:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (13824:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (20736:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (20736:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) + (10368:ℝ) * ((d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) + (41472:ℝ) * ((d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) + (5184:ℝ) * ((d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) + (10368:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) + (2592:ℝ) * ((d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) + (13824:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (9216:ℝ) * (d y a * (d y b)^3 * (d a c)^3 * d b c) + (3456:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (13824:ℝ) * (d y a * (d y b)^3 * d a a * d a c * d b c * d c c) + (41472:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (82944:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (13824:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (41472:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (41472:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (20736:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (13824:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (82944:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (41472:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (41472:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (20736:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (41472:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (9216:ℝ) * (d y a * (d y c)^3 * (d a b)^3 * d b c) + (13824:ℝ) * (d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) + (13824:ℝ) * (d y a * (d y c)^3 * d a a * d a b * d b b * d b c) + (3456:ℝ) * (d y a * (d y c)^3 * d a a * d a c * (d b b)^2) + (576:ℝ) * ((d y b)^4 * (d a c)^4) + (1728:ℝ) * ((d y b)^4 * d a a * (d a c)^2 * d c c) + (216:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (9216:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (13824:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (13824:ℝ) * ((d y b)^3 * d y c * d a a * (d a c)^2 * d b c) + (3456:ℝ) * ((d y b)^3 * d y c * (d a a)^2 * d b c * d c c) + (20736:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (10368:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (41472:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (10368:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (5184:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (2592:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) + (9216:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (13824:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (13824:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (3456:ℝ) * (d y b * (d y c)^3 * (d a a)^2 * d b b * d b c) + (576:ℝ) * ((d y c)^4 * (d a b)^4) + (1728:ℝ) * ((d y c)^4 * d a a * (d a b)^2 * d b b) + (216:ℝ) * ((d y c)^4 * (d a a)^2 * (d b b)^2) + (10368:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (2592:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (13824:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (20736:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (10368:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) + (2592:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) + (1728:ℝ) * (d y y * (d y a)^2 * d a a * (d b c)^4) + (5184:ℝ) * (d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) + (648:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (3456:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (41472:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (41472:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (20736:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (13824:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (20736:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (5184:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (13824:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (20736:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) + (13824:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (41472:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (20736:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (41472:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (3456:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (13824:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (20736:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (20736:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (5184:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c) + (10368:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (13824:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (1728:ℝ) * (d y y * (d y b)^2 * (d a c)^4 * d b b) + (2592:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (20736:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (10368:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) + (5184:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) + (2592:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) + (648:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) + (13824:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (41472:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (13824:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (20736:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (41472:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (20736:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (20736:ℝ) * (d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) + (3456:ℝ) * (d y y * d y b * d y c * (d a a)^2 * (d b c)^3) + (5184:ℝ) * (d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c) + (1728:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (13824:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (10368:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (10368:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (5184:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (20736:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (2592:ℝ) * (d y y * (d y c)^2 * d a a * (d a c)^2 * (d b b)^2) + (2592:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * d b b * (d b c)^2) + (648:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c) + (216:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (3456:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (5184:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (2592:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (3456:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (216:ℝ) * ((d y y)^2 * (d a c)^4 * (d b b)^2) + (2592:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (648:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (3456:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (5184:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c) + (2592:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * d b b * (d b c)^2) + (648:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c) + (216:ℝ) * ((d y y)^2 * (d a a)^2 * (d b c)^4) + (648:ℝ) * ((d y y)^2 * (d a a)^2 * d b b * (d b c)^2 * d c c) + (81:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(1 / 1:ℝ) * sphere 6 (fun x => (d y x)^4 * (d a x)^4 * (d b x)^4 * (d c x)^4)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4444 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g71 T hu y,g70 T hu y,g69 T hu y,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g77 T hu y,g76 T hu y,g79 T hu y,g78 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g95 T hu y,g94 T hu y,g96 T hu y,g97 T hu y,g93 T hu y,g92 T hu y,g100 T hu y,g101 T hu y,g98 T hu y,g99 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g116 T hu y,g117 T hu y,g114 T hu y,g115 T hu y,g120 T hu y,g119 T hu y,g118 T hu y,g124 T hu y,g122 T hu y,g123 T hu y,g121 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g131 T hu y,g137 T hu y,g136 T hu y,g135 T hu y,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g23 T hu y,g22 T hu y,g17 T hu y,g16 T hu y,g15 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y,g48 T hu y,g49 T hu y,g50 T hu y,g44 T hu y,g45 T hu y,g47 T hu y,g46 T hu y,g43 T hu y,g42 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g56 T hu y,g52 T hu y,g51 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y,g65 T hu y,g61 T hu y,g60 T hu y,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g14 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y,g8 T hu y,g7 T hu y,g2 T hu y,g1 T hu y,g0 T hu y]
    all_goals ring

end

end S6
