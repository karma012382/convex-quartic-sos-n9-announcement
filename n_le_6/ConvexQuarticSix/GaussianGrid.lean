import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! A finite positive quadrature grid whose moments agree with the Gaussian moments up to degree eight in each coordinate. -/

namespace SphereMoment

open Finset

set_option maxRecDepth 8000

set_option maxHeartbeats 2000000

def moment : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k+2 => (k+1) * moment k

lemma odd (k : ℕ) : moment (2*k+1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,show 2*k+2+1 = 2*k+1+2 by omega,moment,ih,mul_zero]

def node : Fin 9 → ℕ := ![0,1,2,4,5,10,11,20,21]

def mass : Fin 9 → ℕ := ![291456720007200000,344207795500800000,14625640260000000,
  53337777075000000,20007875875680000,2737533062880000,1154855750400000,18614451240000,12310768800000]

def total : ℕ := 727559122752000000

theorem exact_nodes : ∀ k : Fin 9, (∑ j, mass j * node j ^ k.val) = total * moment (2*k.val) := by
  decide +kernel

noncomputable section

abbrev Grid := Fin 9 × Bool

def z (p : Grid) : ℝ := if p.2 then Real.sqrt (node p.1) else -Real.sqrt (node p.1)

def w (p : Grid) : ℝ := (mass p.1 : ℝ) / (2 * total)

lemma w_pos (p : Grid) : 0 ≤ w p := by unfold w; positivity

lemma total_pos : (0:ℝ) < total := by norm_num [total]

lemma wick1 (k : ℕ) (hk : k ≤ 16) :
    (∑ p, w p * z p ^ k) = (moment k : ℝ) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,w,z,ite_true,Bool.false_eq_true,ite_false]
  rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [show k = 2*j by omega]
    have he := congrArg (Nat.cast (R := ℝ)) (exact_nodes ⟨j,by omega⟩)
    simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at he
    simp only [pow_mul,neg_sq,Real.sq_sqrt (Nat.cast_nonneg _)]
    have h (i : Fin 9) :
        (mass i : ℝ) / (2*total) * (node i : ℝ)^j + (mass i : ℝ) / (2*total) * (node i : ℝ)^j =
          ((mass i : ℝ) * (node i : ℝ)^j) / total := by ring
    simp_rw [h]
    rw [← sum_div,he,mul_div_cancel_left₀ _ total_pos.ne']
  · rw [hj,odd]
    simp only [pow_succ _ (2*j),pow_mul,neg_sq,mul_neg,add_neg_cancel,Finset.sum_const_zero,Nat.cast_zero]

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → ℝ

def grid (p : Fin n → Grid) : V n := fun i => z (p i)

def avg (f : V n → ℝ) := ∑ p : Fin n → Grid, (∏ i, w (p i)) * f (grid p)

def mon (a : Fin n → ℕ) (x : V n) := ∏ i, x i ^ a i

def wick (a : Fin n → ℕ) : ℝ := ∏ i, (moment (a i) : ℝ)

def deg (a : Fin n → ℕ) := ∑ i, a i

def R (x : V n) := ∑ i, (x i)^2

def more (a : Fin n → ℕ) (i : Fin n) := a + Pi.single i 2

def rise (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => r * rise (r+2) k

lemma avg_nonneg {f : V n → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => w_pos _) (h _)

lemma gaussian (a : Fin n → ℕ) (ha : deg a ≤ 16) : avg (mon a) = wick a := by
  have hh (i : Fin n) : a i ≤ 16 :=
    le_trans (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)) ha
  have e := Fintype.prod_sum (κ := fun _ : Fin n => Grid) (fun i p => w p * z p ^ a i)
  simp only [prod_mul_distrib] at e
  simp_rw [fun i => wick1 (a i) (hh i)] at e
  exact e.symm

lemma more_deg (a : Fin n → ℕ) (i : Fin n) : deg (more a i) = deg a + 2 := by
  simp [deg,more,Pi.single_apply,sum_add_distrib]

lemma more_mon (a : Fin n → ℕ) (i : Fin n) (x : V n) :
    mon (more a i) x = mon a x * x i ^ 2 := by
  simp only [mon,more,Pi.add_apply,pow_add,prod_mul_distrib]
  congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

lemma more_wick (a : Fin n → ℕ) (i : Fin n) :
    wick (more a i) = ((a i:ℝ)+1) * wick a := by
  unfold wick
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => (moment (a j):ℝ)) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, (moment (more a i j) : ℝ)) =
      ∏ j ∈ univ.erase i, (moment (a j) : ℝ) := by
    refine prod_congr rfl fun j hj => ?_
    simp [more,Pi.single_eq_of_ne (mem_erase.mp hj).1]
  rw [h]
  simp only [more,Pi.add_apply,Pi.single_eq_same,moment,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]

theorem radial (a : Fin n → ℕ) (k : ℕ) (h : deg a + 2*k ≤ 16) :
    avg (fun x => mon a x * R x ^ k) = wick a * rise (n + deg a) k := by
  induction k generalizing a with
  | zero => simpa [rise] using gaussian a (by omega)
  | succ k ih =>
    have step (x : V n) : mon a x * R x ^ (k+1) = ∑ i, mon (more a i) x * R x ^ k := by
      rw [pow_succ]; simp only [more_mon]
      rw [← sum_mul,← mul_sum,← show R x = ∑ i, x i ^ 2 from rfl]
      ring
    have e : avg (fun x => mon a x * R x ^ (k+1)) =
        ∑ i, avg (fun x => mon (more a i) x * R x ^ k) := by
      simp only [avg,step,mul_sum]
      exact sum_comm
    rw [e]
    simp_rw [fun i => ih (more a i) (by rw [more_deg]; omega),more_deg,more_wick]
    rw [← sum_mul,← sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        ← Nat.cast_sum,← show deg a = ∑ i,a i from rfl,rise,Nat.cast_add,← Nat.add_assoc]
    ring

end

end SphereMoment
