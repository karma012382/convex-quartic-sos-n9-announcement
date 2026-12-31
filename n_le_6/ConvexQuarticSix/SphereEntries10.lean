import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 10 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_10_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 0 = (2177280:ℝ) * z0 T y + (1935360:ℝ) * z1 T y + (1451520:ℝ) * z3 T y + (2903040:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (80640:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (483840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (241920:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (241920:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (120960:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (241920:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d y x)^3 * (d a x)^3 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g98 T hu y,g28 T hu y,g24 T hu y,g44 T hu y]
    all_goals ring

lemma s_10_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 1 = (8709120:ℝ) * z0 T y + (5806080:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (483840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (967680:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y b * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g28 T hu y,g24 T hu y,g44 T hu y]
    all_goals ring

lemma s_10_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 2 = (967680:ℝ) * z0 T y + (3870720:ℝ) * z1 T y + (1935360:ℝ) * z3 T y + (7741440:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (1290240:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (322560:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (322560:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (161280:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2220 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g98 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_10_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 3 = (641520:ℝ) * z0 T y + (648000:ℝ) * z1 T y + (531360:ℝ) * z3 T y + (1166400:ℝ) * z4 T y + (51840:ℝ) * z6 T y + (233280:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (25920:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (6480:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (38880:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (155520:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (77760:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (19440:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (38880:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (51840:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (77760:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (155520:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (77760:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (155520:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (51840:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (51840:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (25920:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (19440:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (155520:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (77760:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (38880:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (9720:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (77760:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (51840:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (19440:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (77760:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (77760:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (155520:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (25920:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (77760:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (77760:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (38880:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d y x)^3 * (d a x)^3 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 c y a b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g82 T hu y,g83 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y]
    all_goals ring

lemma s_10_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 4 = (466560:ℝ) * z0 T y + (725760:ℝ) * z1 T y + (449280:ℝ) * z3 T y + (1451520:ℝ) * z4 T y + (207360:ℝ) * z7 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (1451520:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (207360:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (829440:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (69120:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (103680:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (207360:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (207360:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (103680:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (103680:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (207360:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (34560:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (103680:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (103680:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (51840:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d c x)^3 * (d y x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3322 a c y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g88 T hu y,g90 T hu y,g89 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y]
    all_goals ring

lemma s_10_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 5 = (2799360:ℝ) * z0 T y + (2419200:ℝ) * z3 T y + (276480:ℝ) * z6 T y + (1244160:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (103680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (829440:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (414720:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (207360:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (207360:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (51840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (414720:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (276480:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (414720:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (414720:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (829440:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (138240:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (414720:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (414720:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (207360:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y b * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d b x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y]
    all_goals ring

lemma s_10_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 6 = (725760:ℝ) * z0 T y + (1451520:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (1935360:ℝ) * z4 T y + (967680:ℝ) * z9 T y + (967680:ℝ) * z10 T y + (1935360:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (1935360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (483840:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (483840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (241920:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (967680:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (483840:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (967680:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (967680:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (967680:ℝ) * (d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) + (483840:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * (d y c)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^2 * (d c x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3221 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g134 T hu y,g132 T hu y,g133 T hu y]
    all_goals ring

lemma s_10_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 7 = (311040:ℝ) * z0 T y + (1244160:ℝ) * z1 T y + (622080:ℝ) * z3 T y + (2764800:ℝ) * z4 T y + (138240:ℝ) * z7 T y + (1658880:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (138240:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (34560:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (138240:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (552960:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (552960:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (552960:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (276480:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (138240:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (34560:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (552960:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (552960:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (276480:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (138240:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (552960:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (138240:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (138240:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (69120:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (34560:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (276480:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (138240:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (69120:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (69120:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (17280:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d y x)^2 * (d a x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4222 c y a b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g82 T hu y,g83 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y]
    all_goals ring

lemma s_10_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 8 = (241920:ℝ) * z0 T y + (967680:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (2903040:ℝ) * z4 T y + (3870720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (967680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (483840:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (967680:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (967680:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (483840:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (483840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (1935360:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (483840:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (483840:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (241920:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^3 * (d a x)^2 * (d b x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3221 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g88 T hu y,g90 T hu y,g89 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y]
    all_goals ring

lemma s_10_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 9 = (466560:ℝ) * z0 T y + (449280:ℝ) * z1 T y + (518400:ℝ) * z3 T y + (1036800:ℝ) * z4 T y + (207360:ℝ) * z6 T y + (622080:ℝ) * z7 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (1451520:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (207360:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (207360:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (829440:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (414720:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (207360:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (207360:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (103680:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (69120:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (34560:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (207360:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (207360:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (103680:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (207360:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (207360:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (103680:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (414720:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (103680:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (103680:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (51840:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d y x)^3 * (d c x)^3 * (d a x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3322 y c a b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g83 T hu y,g90 T hu y,g89 T hu y,g100 T hu y,g105 T hu y,g106 T hu y,g112 T hu y,g113 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g128 T hu y,g134 T hu y,g133 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g48 T hu y,g49 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g55 T hu y,g54 T hu y]
    all_goals ring

lemma s_10_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 10 = (80640:ℝ) * z0 T y + (483840:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (1935360:ℝ) * z4 T y + (645120:ℝ) * z7 T y + (645120:ℝ) * z9 T y + (1290240:ℝ) * z10 T y + (2903040:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (161280:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (645120:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (1290240:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (1290240:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (645120:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (322560:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (161280:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (1290240:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (645120:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (322560:ℝ) * (d y b * (d y c)^3 * (d a b)^3 * d a c) + (161280:ℝ) * (d y b * (d y c)^3 * d a a * d a b * d a c * d b b) + (161280:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (645120:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (161280:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (161280:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (80640:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y b * d y c * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d y x)^2 * (d a x)^2 * (d b x)^2 * (d c x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2222 y a b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g90 T hu y,g89 T hu y,g105 T hu y,g106 T hu y,g112 T hu y,g113 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g128 T hu y,g134 T hu y,g133 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g55 T hu y,g54 T hu y]
    all_goals ring

end

end S6
