import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 5 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_5_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 0 = (10160640:ℝ) * z0 T y + (138240:ℝ) * z2 T y + (1105920:ℝ) * z3 T y := by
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

lemma s_5_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 1 = (60963840:ℝ) * z0 T y + (1935360:ℝ) * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (967680:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (120960:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^4)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4400 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g9 T hu y,g3 T hu y,g0 T hu y]
    all_goals ring

lemma s_5_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 2 = (10160640:ℝ) * z0 T y + (1935360:ℝ) * z3 T y := by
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

lemma s_5_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 3 = (3304800:ℝ) * z0 T y + (112320:ℝ) * z2 T y + (898560:ℝ) * z3 T y + (34560:ℝ) * z5 T y + (138240:ℝ) * z6 T y + (414720:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (34560:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) + (8640:ℝ) * (d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) + (46080:ℝ) * (d y y * (d y a)^2 * d a b * d a c * (d b c)^3) + (69120:ℝ) * (d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) + (34560:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) + (8640:ℝ) * (d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) + (5760:ℝ) * (d y y * (d y a)^2 * d a a * (d b c)^4) + (17280:ℝ) * (d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) + (2160:ℝ) * (d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) + (11520:ℝ) * (d y y * d y a * d y b * (d a b)^3 * (d c c)^2) + (138240:ℝ) * (d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) + (138240:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) + (69120:ℝ) * (d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) + (46080:ℝ) * (d y y * d y a * d y b * (d a c)^3 * d b b * d b c) + (69120:ℝ) * (d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) + (17280:ℝ) * (d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) + (46080:ℝ) * (d y y * d y a * d y b * d a a * d a c * (d b c)^3) + (69120:ℝ) * (d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) + (46080:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (138240:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (69120:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (138240:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (11520:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (46080:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (69120:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (69120:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (17280:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c) + (34560:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (46080:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (5760:ℝ) * (d y y * (d y b)^2 * (d a c)^4 * d b b) + (8640:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (69120:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (34560:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) + (17280:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) + (8640:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) + (2160:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) + (46080:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (138240:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (46080:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (69120:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (138240:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (69120:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (69120:ℝ) * (d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) + (11520:ℝ) * (d y y * d y b * d y c * (d a a)^2 * (d b c)^3) + (17280:ℝ) * (d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c) + (5760:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (46080:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (34560:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (34560:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (17280:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (69120:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (8640:ℝ) * (d y y * (d y c)^2 * d a a * (d a c)^2 * (d b b)^2) + (8640:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * d b b * (d b c)^2) + (2160:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c) + (1440:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (23040:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (34560:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (17280:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (23040:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (1440:ℝ) * ((d y y)^2 * (d a c)^4 * (d b b)^2) + (17280:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (4320:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (23040:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (34560:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c) + (17280:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * d b b * (d b c)^2) + (4320:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c) + (1440:ℝ) * ((d y y)^2 * (d a a)^2 * (d b c)^4) + (4320:ℝ) * ((d y y)^2 * (d a a)^2 * d b b * (d b c)^2 * d c c) + (540:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d c x)^4 * (d y x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4442 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g19 T hu y,g18 T hu y,g21 T hu y,g20 T hu y,g23 T hu y,g22 T hu y,g17 T hu y,g16 T hu y,g15 T hu y,g28 T hu y,g29 T hu y,g31 T hu y,g30 T hu y,g32 T hu y,g25 T hu y,g24 T hu y,g27 T hu y,g26 T hu y,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y,g48 T hu y,g49 T hu y,g50 T hu y,g44 T hu y,g45 T hu y,g47 T hu y,g46 T hu y,g43 T hu y,g42 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g56 T hu y,g52 T hu y,g51 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y,g65 T hu y,g61 T hu y,g60 T hu y,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g14 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y,g8 T hu y,g7 T hu y,g2 T hu y,g1 T hu y,g0 T hu y]
    all_goals ring

lemma s_5_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 4 = (3304800:ℝ) * z0 T y + (25920:ℝ) * z2 T y + (1347840:ℝ) * z3 T y + (207360:ℝ) * z6 T y + (622080:ℝ) * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => (103680:ℝ) * (d y y * d y a * d y c * (d a b)^3 * d b c * d c c) + (311040:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) + (155520:ℝ) * (d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) + (311040:ℝ) * (d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) + (25920:ℝ) * (d y y * d y a * d y c * (d a c)^3 * (d b b)^2) + (103680:ℝ) * (d y y * d y a * d y c * d a a * d a b * (d b c)^3) + (155520:ℝ) * (d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) + (155520:ℝ) * (d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) + (38880:ℝ) * (d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c) + (103680:ℝ) * (d y y * d y b * d y c * (d a b)^3 * d a c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) + (103680:ℝ) * (d y y * d y b * d y c * d a b * (d a c)^3 * d b b) + (155520:ℝ) * (d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) + (311040:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) + (155520:ℝ) * (d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) + (155520:ℝ) * (d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) + (25920:ℝ) * (d y y * d y b * d y c * (d a a)^2 * (d b c)^3) + (38880:ℝ) * (d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c) + (25920:ℝ) * (d y y * (d y c)^2 * (d a b)^4 * d c c) + (207360:ℝ) * (d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) + (155520:ℝ) * (d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) + (155520:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) + (77760:ℝ) * (d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) + (311040:ℝ) * (d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) + (38880:ℝ) * (d y y * (d y c)^2 * d a a * (d a c)^2 * (d b b)^2) + (38880:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * d b b * (d b c)^2) + (9720:ℝ) * (d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * d y c / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d c x)^3 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4431 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g37 T hu y,g39 T hu y,g38 T hu y,g40 T hu y,g41 T hu y,g34 T hu y,g33 T hu y,g36 T hu y,g35 T hu y,g57 T hu y,g58 T hu y,g59 T hu y,g53 T hu y,g55 T hu y,g54 T hu y,g56 T hu y,g52 T hu y,g51 T hu y,g66 T hu y,g67 T hu y,g68 T hu y,g63 T hu y,g138 T hu y,g64 T hu y,g65 T hu y,g61 T hu y,g60 T hu y]
    all_goals ring

lemma s_5_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 5 = (19828800:ℝ) * z0 T y + (1710720:ℝ) * z2 T y + (622080:ℝ) * z5 T y := by
  refine Eq.trans (b:=E T (fun a b c => (25920:ℝ) * ((d y y)^2 * (d a b)^4 * (d c c)^2) + (414720:ℝ) * ((d y y)^2 * (d a b)^3 * d a c * d b c * d c c) + (622080:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) + (311040:ℝ) * ((d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) + (414720:ℝ) * ((d y y)^2 * d a b * (d a c)^3 * d b b * d b c) + (25920:ℝ) * ((d y y)^2 * (d a c)^4 * (d b b)^2) + (311040:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) + (77760:ℝ) * ((d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) + (414720:ℝ) * ((d y y)^2 * d a a * d a b * d a c * (d b c)^3) + (622080:ℝ) * ((d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c) + (311040:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * d b b * (d b c)^2) + (77760:ℝ) * ((d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c) + (25920:ℝ) * ((d y y)^2 * (d a a)^2 * (d b c)^4) + (77760:ℝ) * ((d y y)^2 * (d a a)^2 * d b b * (d b c)^2 * d c c) + (9720:ℝ) * ((d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y y)^2 / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^4 * (d c x)^4)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4440 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g9 T hu y,g10 T hu y,g12 T hu y,g11 T hu y,g13 T hu y,g14 T hu y,g4 T hu y,g3 T hu y,g6 T hu y,g5 T hu y,g8 T hu y,g7 T hu y,g2 T hu y,g1 T hu y,g0 T hu y]
    all_goals ring

end

end S6
