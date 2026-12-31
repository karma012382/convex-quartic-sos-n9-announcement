import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 8 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_8_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 0 = (2177280:ℝ) * z0 T y + (2903040:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (2903040:ℝ) * z4 T y := by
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

lemma s_8_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 1 = (8709120:ℝ) * z0 T y + (5806080:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (1451520:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * d y b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3300 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_8_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 2 = (2903040:ℝ) * z0 T y + (5806080:ℝ) * z1 T y + (5806080:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (967680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (483840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 * d y b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d b x)^3 * (d a x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 b a y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g72 T hu y,g82 T hu y,g80 T hu y]
    all_goals ring

lemma s_8_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 3 = (641520:ℝ) * z0 T y + (933120:ℝ) * z1 T y + (298080:ℝ) * z3 T y + (1321920:ℝ) * z4 T y + (77760:ℝ) * z7 T y + (103680:ℝ) * z9 T y + (155520:ℝ) * z10 T y + (777600:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (77760:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (19440:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (51840:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (77760:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (38880:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (311040:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (155520:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (77760:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (77760:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (19440:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (51840:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (77760:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (77760:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (51840:ℝ) * (d y a * (d y b)^3 * (d a c)^3 * d b c) + (19440:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (77760:ℝ) * (d y a * (d y b)^3 * d a a * d a c * d b c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (51840:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (77760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (25920:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (38880:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (77760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) + (6480:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (77760:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (77760:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (25920:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (38880:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (9720:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (25920:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (38880:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d b x)^3 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4332 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g100 T hu y,g101 T hu y,g98 T hu y,g99 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y]
    all_goals ring

lemma s_8_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 4 = (466560:ℝ) * z0 T y + (933120:ℝ) * z1 T y + (311040:ℝ) * z3 T y + (1866240:ℝ) * z4 T y + (1866240:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (311040:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (622080:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (311040:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (103680:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (155520:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (622080:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (311040:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (155520:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (103680:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (622080:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (155520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (311040:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * d y c / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d c x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3331 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y]
    all_goals ring

lemma s_8_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 5 = (2799360:ℝ) * z0 T y + (2695680:ℝ) * z3 T y + (1244160:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (103680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (1244160:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (1244160:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (622080:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (414720:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (622080:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (155520:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (414720:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (622080:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * d y b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4330 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y]
    all_goals ring

lemma s_8_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 6 = (725760:ℝ) * z0 T y + (1451520:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (2903040:ℝ) * z4 T y + (2903040:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) + (2903040:ℝ) * (d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) + (1451520:ℝ) * (d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) + (1451520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) + (725760:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) + (1451520:ℝ) * (d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * d y b * (d y c)^2 / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d c x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g111 T hu y,g112 T hu y,g113 T hu y,g109 T hu y,g108 T hu y,g110 T hu y]
    all_goals ring

lemma s_8_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 7 = (933120:ℝ) * z0 T y + (1866240:ℝ) * z1 T y + (138240:ℝ) * z3 T y + (2280960:ℝ) * z4 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (829440:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (414720:ℝ) * ((d y a)^3 * d y b * d a b * (d b c)^2 * d c c) + (103680:ℝ) * ((d y a)^3 * d y b * d a b * d b b * (d c c)^2) + (276480:ℝ) * ((d y a)^3 * d y b * d a c * (d b c)^3) + (414720:ℝ) * ((d y a)^3 * d y b * d a c * d b b * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (829440:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (414720:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (829440:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (414720:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (138240:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (207360:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 * d y b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d b x)^3 * (d a x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 c b a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g73 T hu y,g72 T hu y,g75 T hu y,g74 T hu y,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y]
    all_goals ring

lemma s_8_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 8 = (725760:ℝ) * z0 T y + (1451520:ℝ) * z1 T y + (483840:ℝ) * z3 T y + (2903040:ℝ) * z4 T y + (2903040:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1451520:ℝ) * ((d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) + (2903040:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) + (1451520:ℝ) * ((d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) + (1451520:ℝ) * ((d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) + (483840:ℝ) * ((d y a)^2 * d y b * d y c * d a a * (d b c)^3) + (725760:ℝ) * ((d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y a)^2 * d y b * d y c / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 b c a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g88 T hu y,g90 T hu y,g89 T hu y,g91 T hu y,g87 T hu y,g86 T hu y]
    all_goals ring

end

end S6
