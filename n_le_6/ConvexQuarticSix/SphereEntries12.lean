import ConvexQuarticSix.Petals
import ConvexQuarticSix.Diagrams
import ConvexQuarticSix.Moments8

/-! Row 12 of the sphere block: each entry is written as a combination of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma s_12_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 0 = (2903040:ℝ) * z0 T y + (5806080:ℝ) * z1 T y + (5806080:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (967680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (967680:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (483840:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * (d y x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g98 T hu y,g44 T hu y]
    all_goals ring

lemma s_12_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 1 = (29030400:ℝ) * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (4838400:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y b)^2 * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^3 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3100 a b y c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g44 T hu y]
    all_goals ring

lemma s_12_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 2 = (9676800:ℝ) * z1 T y + (19353600:ℝ) * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (3225600:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (1612800:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d y b)^2 * d a b * (d c c)^2 / 6:ℝ) * sphere 6 (fun x => (d a x)^2 * d y x * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2110 a y b c]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g98 T hu y]
    all_goals ring

lemma s_12_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 3 = (933120:ℝ) * z0 T y + (1866240:ℝ) * z1 T y + (2280960:ℝ) * z4 T y + (138240:ℝ) * z6 T y + (276480:ℝ) * z9 T y + (414720:ℝ) * z10 T y + (829440:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (103680:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (414720:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (414720:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (103680:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (829440:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (829440:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (414720:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (276480:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (414720:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (207360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (414720:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (207360:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (138240:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (51840:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (207360:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * (d y x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4321 c a y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g83 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y]
    all_goals ring

lemma s_12_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 4 = (725760:ℝ) * z0 T y + (1451520:ℝ) * z1 T y + (2903040:ℝ) * z4 T y + (483840:ℝ) * z9 T y + (1451520:ℝ) * z10 T y + (1451520:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1451520:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (1451520:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (725760:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) + (483840:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (725760:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (1451520:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (725760:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (1451520:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d c x)^3 * d y x * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3311 a c y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g105 T hu y,g106 T hu y,g102 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g127 T hu y,g128 T hu y]
    all_goals ring

lemma s_12_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 5 = (10160640:ℝ) * z0 T y + (1935360:ℝ) * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => (2903040:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (1935360:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (725760:ℝ) * (d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) + (2903040:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y b)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^3 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4310 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g48 T hu y,g49 T hu y,g44 T hu y,g45 T hu y]
    all_goals ring

lemma s_12_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 6 = (2903040:ℝ) * z0 T y + (5806080:ℝ) * z4 T y + (5806080:ℝ) * z10 T y := by
  refine Eq.trans (b:=E T (fun a b c => (5806080:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (2903040:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) + (5806080:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * (d y c)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d a x)^3 * (d c x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 a c b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g130 T hu y,g127 T hu y,g128 T hu y]
    all_goals ring

lemma s_12_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 7 = (3386880:ℝ) * z1 T y + (6773760:ℝ) * z4 T y + (1935360:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * ((d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) + (1935360:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (967680:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (241920:ℝ) * (d y a * (d y b)^3 * d a a * d a b * (d c c)^2) + (1935360:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (1935360:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (967680:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d y b)^2 * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^4 * (d a x)^2 * d y x * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w4211 c a y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g82 T hu y,g83 T hu y,g100 T hu y,g98 T hu y,g105 T hu y,g106 T hu y,g102 T hu y]
    all_goals ring

lemma s_12_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 8 = (2903040:ℝ) * z1 T y + (5806080:ℝ) * z4 T y + (5806080:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (5806080:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (5806080:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (2903040:ℝ) * (d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y a * (d y b)^2 * d y c * d a b / 1:ℝ) * sphere 6 (fun x => (d c x)^3 * (d a x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g105 T hu y,g106 T hu y,g102 T hu y]
    all_goals ring

lemma s_12_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 9 = (725760:ℝ) * z0 T y + (1451520:ℝ) * z1 T y + (1935360:ℝ) * z4 T y + (483840:ℝ) * z6 T y + (967680:ℝ) * z9 T y + (967680:ℝ) * z10 T y + (1935360:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (483840:ℝ) * ((d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) + (967680:ℝ) * (d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) + (967680:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (1935360:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (967680:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (483840:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (967680:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (483840:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) + (483840:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (483840:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (241920:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d c x)^3 * (d y x)^2 * (d a x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3221 c y a b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g83 T hu y,g100 T hu y,g105 T hu y,g106 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g128 T hu y,g48 T hu y,g49 T hu y,g45 T hu y]
    all_goals ring

lemma s_12_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 10 = (967680:ℝ) * z1 T y + (3870720:ℝ) * z4 T y + (1935360:ℝ) * z9 T y + (3870720:ℝ) * z10 T y + (3870720:ℝ) * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => (1935360:ℝ) * (d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) + (3870720:ℝ) * (d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) + (1935360:ℝ) * ((d y b)^3 * d y c * d a b * (d a c)^3) + (967680:ℝ) * ((d y b)^3 * d y c * d a a * d a b * d a c * d c c) + (3870720:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (1935360:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * d y c * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d a x)^2 * (d c x)^2 * d y x * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2211 a c y b]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g105 T hu y,g106 T hu y,g124 T hu y,g122 T hu y,g130 T hu y,g128 T hu y]
    all_goals ring

lemma s_12_11 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 11 = (8709120:ℝ) * z0 T y + (5806080:ℝ) * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => (5806080:ℝ) * (d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) + (5806080:ℝ) * (d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) + (2903040:ℝ) * (d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=(d y y * (d y b)^2 * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d c x)^3 * (d a x)^2 * d b x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w3210 c a b y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g48 T hu y,g49 T hu y,g45 T hu y]
    all_goals ring

lemma s_12_12 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 12 = (9676800:ℝ) * z4 T y + (19353600:ℝ) * z10 T y := by
  refine Eq.trans (b:=E T (fun a b c => (19353600:ℝ) * ((d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) + (9676800:ℝ) * ((d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c))) ?_ ?_
  · unfold pairS; apply congrArg (E T); funext a b c
    refine Eq.trans (b:=((d y b)^2 * (d y c)^2 * d a b * d a c / 1:ℝ) * sphere 6 (fun x => (d a x)^2 * d b x * d c x)) ?_ ?_
    · rw [← avl];apply congrArg (sphere 6);funext x
      simp only [petal,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      ring
    · rw [w2110 a b c y]
      try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  · simp only [ea,el,g130 T hu y,g128 T hu y]
    all_goals ring

end

end S6
