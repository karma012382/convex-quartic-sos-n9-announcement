import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 6 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_6_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 0 = (3386880:ℝ) * z0 T y + (6773760:ℝ) * z1 T y + (1935360:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (322560:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (161280:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (645120:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (80640:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (161280:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (40320:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d y x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4220 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g80 T hu y,g98 T hu y,g118 T hu y,g44 T hu y,g42 T hu y]
    all_goals ring

lemma s_6_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 1 = (29030400:ℝ) * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1935360:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (483840:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y b)^2 * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4200 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g44 T hu y,g42 T hu y]
    all_goals ring

lemma s_6_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 2 = (2903040:ℝ) * z0 T y + (5806080:ℝ) * z1 T y + (5806080:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (483840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (967680:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d y b)^2 * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d b x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g80 T hu y,g98 T hu y]
    all_goals ring

lemma s_6_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 3 = (1101600:ℝ) * z0 T y + (2203200:ℝ) * z1 T y + (8640:ℝ) * z2 T y + (69120:ℝ) * z3 T y + (1140480:ℝ) * z4 T y + (69120:ℝ) * z6 T y + (17280:ℝ) * z8 T y + (276480:ℝ) * z9 T y + (207360:ℝ) * z10 T y + (414720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (25920:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (207360:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (103680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) + (51840:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) + (12960:ℝ) * ((d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) + (207360:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (138240:ℝ) * (d y a * (d y b)^3 * (d a c)^3 * d b c) + (51840:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (207360:ℝ) * (d y a * (d y b)^3 * d a a * d a c * d b c * d c c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (69120:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (103680:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (17280:ℝ) * ((d y b)^4 * (d a c)^4) + (51840:ℝ) * ((d y b)^4 * d a a * (d a c)^2 * d c c) + (6480:ℝ) * ((d y b)^4 * (d a a)^2 * (d c c)^2) + (138240:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (207360:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (207360:ℝ) * ((d y b)^3 * d y c * d a a * (d a c)^2 * d b c) + (51840:ℝ) * ((d y b)^3 * d y c * (d a a)^2 * d b c * d c c) + (103680:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (25920:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (12960:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) + (51840:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (69120:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (8640:ℝ) * (d y y * (d y b)^2 * (d a c)^4 * d b b) + (12960:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (103680:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (51840:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) + (25920:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) + (12960:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) + (3240:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d c x)^4 * (d y x)^2 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4422 a c y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g83 T hu y,g85 T hu y,g84 T hu y,g81 T hu y,g80 T hu y,g100 T hu y,g101 T hu y,g98 T hu y,g99 T hu y,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g120 T hu y,g119 T hu y,g118 T hu y,g124 T hu y,g122 T hu y,g123 T hu y,g121 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y,g48 T hu y,g49 T hu y,g50 T hu y,g44 T hu y,g45 T hu y,g47 T hu y,g46 T hu y,g43 T hu y,g42 T hu y]
    all_goals ring

lemma s_6_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 4 = (933120:ℝ) * z0 T y + (1866240:ℝ) * z1 T y + (138240:ℝ) * z3 T y + (2280960:ℝ) * z4 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (829440:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (414720:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (829440:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (138240:ℝ) * (d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) + (207360:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) + (276480:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (414720:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (414720:ℝ) * ((d y b)^3 * d y c * d a a * (d a c)^2 * d b c) + (103680:ℝ) * ((d y b)^3 * d y c * (d a a)^2 * d b c * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (829440:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (103680:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (51840:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d y c / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d c x)^3 * (d b x)^2 * d y x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 a c b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g105 T hu y,g106 T hu y,g107 T hu y,g102 T hu y,g104 T hu y,g103 T hu y,g124 T hu y,g122 T hu y,g123 T hu y,g121 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y]
    all_goals ring

lemma s_6_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 5 = (10160640:ℝ) * z0 T y + (138240:ℝ) * z2 T y + (1105920:ℝ) * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => (829440:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (1105920:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (138240:ℝ) * (d y y * (d y b)^2 * (d a c)^4 * d b b) + (207360:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (1658880:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) + (829440:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) + (414720:ℝ) * (d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) + (207360:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) + (51840:ℝ) * (d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y b)^2 / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d c x)^4 * (d b x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4420 a c b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g48 T hu y,g49 T hu y,g50 T hu y,g44 T hu y,g45 T hu y,g47 T hu y,g46 T hu y,g43 T hu y,g42 T hu y]
    all_goals ring

lemma s_6_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 6 = (3386880:ℝ) * z0 T y + (6773760:ℝ) * z4 T y + (1935360:ℝ) * z10 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1935360:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (967680:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (3870720:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (967680:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) + (483840:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) + (241920:ℝ) * ((d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * (d y c)^2 / 1:ℝ) * sphere 6 (fun x => (d a x)^4 * (d b x)^2 * (d c x)^2)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4220 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g130 T hu y,g127 T hu y,g128 T hu y,g129 T hu y,g126 T hu y,g125 T hu y]
    all_goals ring

end

end S6
