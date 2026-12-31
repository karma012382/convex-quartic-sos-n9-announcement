import ConvexQuarticSix.UpperPair

/-! Finite formulas for the pairings of the upper test vectors. -/

set_option linter.unusedSimpArgs false

namespace S6

open SixTests SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2600000

set_option maxRecDepth 11000

structure Word where
  h : X → ℝ
  p : X → X
  q : X → X
  r : X → X
  s : X → X

def fix (w : Word) (k l : I) : Slot := ⟨fun b => w.h b * w.r b k * w.s b l,w.p,w.q⟩

def fourW (y : X) : Fin 5 → Word :=
  ![⟨fun b => d b y,fun _ => y,id,id,id⟩,
    ⟨fun b => d b y,id,fun _ => y,id,id⟩,
    ⟨fun b => d b y,id,id,fun _ => y,id⟩,
    ⟨fun b => d b y,id,id,id,fun _ => y⟩,
    ⟨fun _ => d y y,id,id,id,id⟩]

def twoW (y : X) : Fin 2 → Slot :=
  ![⟨fun b => (1/6:ℝ) * d b b ^ 2, fun _ => y,fun _ => y⟩,⟨fun b => d b y ^ 2,id,id⟩]

def pairU (T : Q6) (y : X) (i j : Fin 5) :=
  ∑ k, ∑ l, B T (make T (fix (fourW y i) k l)) (make T (fix (fourW y j) k l))

def pairV (T : Q6) (y : X) (i j : Fin 2) := B T (make T (twoW y i)) (make T (twoW y j))

lemma symU (T : Q6) (y : X) (i j : Fin 5) : pairU T y i j = pairU T y j i :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => bswap ..

lemma symV (T : Q6) (y : X) (i j : Fin 2) : pairV T y i j = pairV T y j i := bswap ..

lemma Uformula (T : Q6) (hu : T.Normal 1) (y : X) (i j : Fin 5) :
    pairU T y i j = E T (fun a b c =>
      let f := fourW y i
      let g := fourW y j
      (f.h b * g.h c * d (f.r b) (g.r c) * d (f.s b) (g.s c)) *
        comp a (f.p b) (f.q b) (g.p c) (g.q c)) := by
  simp only [pairU,bb T hu,fix,← et]
  apply congrArg (E T); funext a b c
  simp only [d,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

lemma Vformula (T : Q6) (hu : T.Normal 1) (y : X) (i j : Fin 2) :
    pairV T y i j = E T (fun a b c =>
      let f := twoW y i
      let g := twoW y j
      (f.h b * g.h c) * comp a (f.p b) (f.q b) (g.p c) (g.q c)) := bb T hu _ _

lemma sum5 (f : Fin 5 → H6) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ,add_assoc]

lemma sum2 (f : Fin 2 → H6) : ∑ i, f i = f 0 + f 1 := by simp [Fin.sum_univ_succ]

lemma u4 (r : Fin 11) (T : Q6) (y : X) (k l : I) :
    U4 r T (rankOne y) k l = ∑ i, (Uv r i:ℝ) • make T (fix (fourW y i) k l) := by
  ext i j
  simp only [U4,Matrix.of_apply,rankTr,rankOne,← A4 T,de,← avl,← avsum]
  rw [sum5]
  conv_rhs => simp only [Matrix.add_apply,Matrix.smul_apply,
    make,Matrix.of_apply,smul_eq_mul,Uv,fourW,fix,entry,id_eq,Matrix.cons_val,Fin.val_zero,
    Fin.val_succ,Fin.reduceFinMk,Fin.zero_eta,← avl,← avadd]
  simp only [← avadd,← avl]
  apply congrArg (A T); funext b
  simp only [d,Matrix.trace,Matrix.diag_apply,Matrix.of_apply,sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun m _ => by ring!

lemma u2 (r : Fin 11) (T : Q6) (hu : T.Normal 1) (y : X) :
    U2 r T (rankOne y) = ∑ i, (Vv r i:ℝ) • make T (twoW y i) := by
  ext i j
  have h : A T (fun b => d b y ^ 2 * b i * b j) = T.f (ei i) (ei j) y y := by
    rw [QT.swap,← A4 T]; simp only [de,sq]
  simp only [U2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,lin,Matrix.of_apply,rankAct]
  rw [sum2]
  conv_rhs => simp only [Matrix.add_apply,Matrix.smul_apply,
    make,Matrix.of_apply,smul_eq_mul,Vv,twoW,entry,id_eq,Matrix.cons_val,Fin.val_zero,
    Fin.val_succ,Fin.reduceFinMk,Fin.zero_eta]
  simp only [h,avr,avl,A0 T hu,rankOne,Matrix.of_apply]
  ring!

theorem evaluateU (T : Q6) (r : Fin 11) (y : X) :
    (∑ k, ∑ l, upper T (U4 r T (rankOne y) k l)) =
      ∑ i, ∑ j, ((Uv r i:ℝ) * Uv r j) * pairU T y i j := by
  simp only [u4,upper_sum,pairU,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset I)) (t:=(univ : Finset (Fin 5)))]

end

end S6
