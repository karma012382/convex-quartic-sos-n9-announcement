import ConvexQuarticSix.UpperSlots
import ConvexQuarticSix.Diagrams

/-! Entries of the two upper blocks in terms of contraction diagrams. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma u_0_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 0 0 = (1:ℝ) * z3 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g90 T hu y]
    ring

lemma u_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 1 0 = (1:ℝ) * z4 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g90 T hu y]
    ring

lemma u_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 1 1 = (1:ℝ) * z3 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g90 T hu y]
    ring

lemma u_2_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 0 = (1:ℝ) * z4 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g112 T hu y]
    ring

lemma u_2_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 1 = (1:ℝ) * z4 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g112 T hu y]
    ring

lemma u_2_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 2 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g58 T hu y]
    ring

lemma u_3_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 0 = (1:ℝ) * z4 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g112 T hu y]
    ring

lemma u_3_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 1 = (1:ℝ) * z4 T y + (-1:ℝ) * z11 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g112 T hu y]
    ring

lemma u_3_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 2 = (1:ℝ) * z4 T y + (-1:ℝ) * z10 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g130 T hu y]
    ring

lemma u_3_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 3 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g58 T hu y]
    ring

lemma u_4_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 0 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g39 T hu y]
    ring

lemma u_4_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 1 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g39 T hu y]
    ring

lemma u_4_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 2 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g58 T hu y]
    ring

lemma u_4_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 3 = (1:ℝ) * z3 T y + (-1:ℝ) * z7 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) - (1/1:ℝ) * E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g52 T hu y,g58 T hu y]
    ring

lemma u_4_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 4 = (1:ℝ) * z2 T y + (-1:ℝ) * z5 T y := by
  rw [Uformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b c)^4) - (1/1:ℝ) * E T (fun a b c => (d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,fourW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g2 T hu y,g12 T hu y]
    ring

lemma v_0_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 0 0 = (1:ℝ) * z0 T y + (-1:ℝ) * z1 T y := by
  rw [Vformula T hu]
  refine Eq.trans (b:= (1/216:ℝ) * E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) - (1/36:ℝ) * E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,twoW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g0 T hu y,g69 T hu y]
    ring

lemma v_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 1 0 = (1:ℝ) * z1 T y + (-1:ℝ) * z4 T y := by
  rw [Vformula T hu]
  refine Eq.trans (b:= (1/36:ℝ) * E T (fun a b c => (d y b)^4 * (d a a)^2 * (d c c)^2) - (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,twoW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g118 T hu y,g82 T hu y]
    ring

lemma v_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 1 1 = (1:ℝ) * z4 T y + (-1:ℝ) * z10 T y := by
  rw [Vformula T hu]
  refine Eq.trans (b:= (1/6:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) - (1/1:ℝ) * E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2)) ?_ ?_
  · rw [← el,← el,← es];apply congrArg (E T);funext a b c
    simp only [comp,twoW,id_eq,Matrix.cons_val,Fin.reduceFinMk,Fin.zero_eta,dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    ring
  · simp only [g126 T hu y,g130 T hu y]
    ring

end

end S6
