import ConvexQuarticSix.Separation

/-! A separating functional gives a positive semidefinite moment matrix, which is factored as a Gram matrix. -/

namespace SOSSeparation

open ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 1400000

variable {n : ℕ}

abbrev Form (n : ℕ) := QT (E n)

abbrev Dual (n : ℕ) := (E n → ℝ) →ₗ[ℝ] ℝ

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def poly (T : Form n) (x : E n) := T.f x x x x

def feature (x : E n) (p : P n) := x p.1 * x p.2

def product (p q : P n) (x : E n) := feature x p * feature x q

def G (L : Dual n) : Matrix (P n) (P n) ℝ := Matrix.of fun p q => L (product p q)

def norm4 (x : E n) := (∑ i, x i ^ 2)^2

lemma gramSym (L : Dual n) : (G L).IsSymm := by
  ext i j
  change L (product j i) = L (product i j)
  congr 1; funext x; exact mul_comm _ _

lemma gram_psd (L : Dual n) (hL : ∀ g, IsSOS g → 0 ≤ L g) (v : P n → ℝ) :
    0 ≤ ∑ p, ∑ q, G L p q * (v p * v q) := by
  have h : IsSOS (fun x => evalQ v x ^ 2) :=
    IsSOS.of_fintype (κ := Unit) (fun _ => quad v) (by intro x; simp [quad_eq])
  have eq : (fun x => evalQ v x ^ 2) = ∑ p, ∑ q, (v p * v q) • product p q := by
    funext x
    simp only [evalQ,sq,sum_mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product,feature]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
  have e := hL _ h
  rw [eq] at e
  simp only [map_sum,map_smul,smul_eq_mul] at e
  exact e.trans_eq (sum_congr rfl fun p _ => sum_congr rfl fun q _ => mul_comm _ _)

theorem factor (L : Dual n) (hL : ∀ g, IsSOS g → 0 ≤ L g) :
    ∃ H : P n → Mat n, ∀ p q, G L p q = ∑ a, H a p.1 p.2 * H a q.1 q.2 := by
  obtain ⟨b,hb⟩ := QT.psd_sq _ (gramSym L) (gram_psd L hL)
  refine ⟨fun a => Matrix.of fun i j => b a (i,j),fun p q => ?_⟩
  let e (i : P n) : P n → ℝ := Pi.single i 1
  have hp := hb (e p)
  have hq := hb (e q)
  have h := hb (e p + e q)
  simp only [Pi.add_apply,e,Pi.single_apply,mul_add,mul_ite,
    mul_one,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at hp hq h
  have s : G L q p = G L p q := (gramSym L).apply p q
  simp only [Matrix.of_apply,Prod.mk.eta]
  have r : (∑ a, (b a p + b a q)^2) =
      ∑ a, (b a p)^2 + ∑ a, (b a q)^2 + 2 * ∑ a, b a p * b a q := by
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [hp,hq,h,s,r]

end

end SOSSeparation
