import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 11 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_11_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 0 = (8709120:ℝ) * z0 T y + (483840:ℝ) * z2 T y + (2903040:ℝ) * z3 T y := by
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

lemma s_11_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 1 = (52254720:ℝ) * z0 T y + (5806080:ℝ) * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (1451520:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3300 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g9 T hu y,g3 T hu y]
    all_goals ring

lemma s_11_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 2 = (8709120:ℝ) * z0 T y + (5806080:ℝ) * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (967680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (483840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d b x)^3 * (d a x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 b a y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g18 T hu y,g28 T hu y,g24 T hu y]
    all_goals ring

lemma s_11_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 3 = (2799360:ℝ) * z0 T y + (194400:ℝ) * z2 T y + (1270080:ℝ) * z3 T y + (77760:ℝ) * z5 T y + (259200:ℝ) * z6 T y + (777600:ℝ) * z7 T y := by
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

lemma s_11_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 4 = (2799360:ℝ) * z0 T y + (103680:ℝ) * z2 T y + (1451520:ℝ) * z3 T y + (622080:ℝ) * z6 T y + (1244160:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (311040:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (622080:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (311040:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (311040:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (103680:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (155520:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (622080:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (103680:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (311040:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (155520:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (103680:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (622080:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (311040:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (311040:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (155520:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (311040:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d c x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3331 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y]
    all_goals ring

lemma s_11_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 5 = (16796160:ℝ) * z0 T y + (2695680:ℝ) * z2 T y + (1244160:ℝ) * z5 T y := by
  refine Eq.trans (b:=E T (fun a b c => (103680:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (1244160:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (1244160:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (622080:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (414720:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (622080:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (155520:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (414720:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (622080:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d b x)^3)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4330 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

lemma s_11_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 6 = (8709120:ℝ) * z0 T y + (483840:ℝ) * z2 T y + (2903040:ℝ) * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (2903040:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (1451520:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (1451520:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (725760:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (1451520:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y c)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^3 * (d c x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y]
    all_goals ring

lemma s_11_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 7 = (2799360:ℝ) * z0 T y + (2419200:ℝ) * z3 T y + (276480:ℝ) * z6 T y + (1244160:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (414720:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (103680:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (276480:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (414720:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (103680:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (829440:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (414720:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (207360:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (207360:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (51840:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (414720:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (829440:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (414720:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (414720:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (138240:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (207360:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d b x)^3 * (d a x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 c b a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g25 T hu y,g24 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y]
    all_goals ring

lemma s_11_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 8 = (2177280:ℝ) * z0 T y + (3386880:ℝ) * z3 T y + (2903040:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1451520:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (2903040:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (1451520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (1451520:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (483840:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (725760:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y a * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 b c a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g34 T hu y,g33 T hu y]
    all_goals ring

lemma s_11_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 9 = (2177280:ℝ) * z0 T y + (241920:ℝ) * z2 T y + (1451520:ℝ) * z3 T y + (207360:ℝ) * z5 T y + (483840:ℝ) * z6 T y + (1658880:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (69120:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (103680:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (414720:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (414720:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (207360:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (414720:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (207360:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (414720:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (207360:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (207360:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (207360:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (829440:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (207360:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (207360:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (103680:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (207360:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (207360:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (103680:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (103680:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (207360:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (103680:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (103680:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (34560:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (51840:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d y x)^2 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3322 b c y a]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g21 T hu y,g20 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g48 T hu y,g49 T hu y,g45 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g55 T hu y,g54 T hu y,g67 T hu y,g68 T hu y,g64 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

lemma s_11_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 10 = (2177280:ℝ) * z0 T y + (2419200:ℝ) * z3 T y + (967680:ℝ) * z6 T y + (2903040:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (483840:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (967680:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (483840:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (1935360:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (483840:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (483840:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (241920:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (967680:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (967680:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (483840:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y c * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d a x)^2 * (d c x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3221 b a c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g39 T hu y,g38 T hu y,g40 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g55 T hu y,g54 T hu y,g67 T hu y,g68 T hu y,g64 T hu y]
    all_goals ring

lemma s_11_11 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 11 = (13063680:ℝ) * z0 T y + (3386880:ℝ) * z2 T y + (2903040:ℝ) * z5 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1451520:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (2903040:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (1451520:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (1451520:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (483840:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (725760:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d b x)^3 * (d c x)^3 * (d a x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3320 b c a y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g6 T hu y,g5 T hu y]
    all_goals ring

end

end S6
