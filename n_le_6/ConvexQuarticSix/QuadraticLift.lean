import ConvexQuarticSix.Tests

/-! Linear and quadratic dependence of the test quantities on the moment matrix. -/

namespace SixTests

open SOSSeparation ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 2800000

set_option maxRecDepth 12000

variable {n : ℕ}

def unitEntry (p : P n) : Mat n := Matrix.of fun i j => if p = (i,j) then 1 else 0

def rankOne (x : E n) : Mat n := Matrix.of fun i j => x i * x j

def Lin (f : Mat n → ℝ) := ∀ A : Mat n, f A = ∑ p : P n, A p.1 p.2 * f (unitEntry p)

def Quad (f : Mat n → ℝ) := ∀ (L : Dual n) (H : P n → Mat n),
    (∀ p q, G L p q = ∑ a, H a p.1 p.2 * H a q.1 q.2) →
    L (fun y => f (rankOne y)) = ∑ a, f (H a)

lemma Lin.entry (i j : Fin n) : Lin (fun A : Mat n => A i j) := by
  intro A; simp [unitEntry,mul_ite]

lemma Lin.add {f g : Mat n → ℝ} (h : Lin f) (k : Lin g) : Lin (fun A => f A + g A) := by
  intro A; simp only [mul_add,sum_add_distrib,← h A,← k A]

lemma Lin.left (c : ℝ) {f : Mat n → ℝ} (h : Lin f) : Lin (fun A => c * f A) := by
  intro A; dsimp only; rw [h A,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma Lin.right {f : Mat n → ℝ} (h : Lin f) (c : ℝ) : Lin (fun A => f A * c) := by
  intro A; dsimp only; rw [h A,sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma Lin.sum {ι : Type*} [Fintype ι] {f : Mat n → ι → ℝ} (h : ∀ i, Lin (fun A => f A i)) :
    Lin (fun A => ∑ i, f A i) := by
  intro A
  simp only [mul_sum]; rw [sum_comm (s := (univ : Finset (P n)))]
  exact sum_congr rfl fun i _ => h i A

lemma Lin.tr : Lin (fun A : Mat n => A.trace) := Lin.sum (f := fun A i => A i i) fun i => Lin.entry i i

lemma Lin.prod {f g : Mat n → ℝ} (h : Lin f) (k : Lin g) : Quad (fun A => f A * g A) := by
  intro L H hH
  have e : (fun y => f (rankOne y) * g (rankOne y)) =
      ∑ p, ∑ q, (f (unitEntry p) * g (unitEntry q)) • product p q := by
    funext x
    rw [h (rankOne x),k (rankOne x),sum_mul_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,product,feature,rankOne,Matrix.of_apply]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [e]
  simp only [map_sum,map_smul,smul_eq_mul]
  change (∑ p, ∑ q, f (unitEntry p) * g (unitEntry q) * G L p q) = _
  simp only [hH,mul_sum]
  rw [show (∑ a, f (H a) * g (H a)) = ∑ a, (∑ p : P n, H a p.1 p.2 * f (unitEntry p)) *
    ∑ q : P n, H a q.1 q.2 * g (unitEntry q) from
      sum_congr rfl fun a _ => by rw [← h (H a),← k (H a)]]
  simp only [sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun a _ => by ring

lemma Quad.sub {f g : Mat n → ℝ} (h : Quad f) (k : Quad g) : Quad (fun A => f A - g A) := by
  intro L H hH
  change L ((fun y => f (rankOne y)) - (fun y => g (rankOne y))) = _
  rw [map_sub,h L H hH,k L H hH,sum_sub_distrib]

lemma Quad.scale (c : ℝ) {f : Mat n → ℝ} (h : Quad f) : Quad (fun A => c * f A) := by
  intro L H hH
  change L (c • (fun y => f (rankOne y))) = _
  rw [map_smul,h L H hH,smul_eq_mul,mul_sum]

lemma Quad.right {f : Mat n → ℝ} (h : Quad f) (c : ℝ) : Quad (fun A => f A * c) := by
  simpa only [mul_comm c] using h.scale c

lemma Quad.sum {ι : Type*} [Fintype ι] {f : Mat n → ι → ℝ} (h : ∀ i, Quad (fun A => f A i)) :
    Quad (fun A => ∑ i, f A i) := by
  intro L H hH
  rw [show (fun y => ∑ i, f (rankOne y) i) = ∑ i, fun y => f (rankOne y) i from
    by funext x; simp only [Finset.sum_apply],map_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => h i L H hH

lemma Quad.sphere {f : Mat n → E n → ℝ} (h : ∀ i, Quad (fun A => f A i)) :
    Quad (fun A => SphereMoment.sphere n (f A)) := by
  change Quad fun A => ∑ p : Fin n → SphereMoment.Grid, (∏ i, SphereMoment.w (p i)) *
    (SphereMoment.R (SphereMoment.grid p) ^ 8 *
    f A ((Real.sqrt (SphereMoment.R (SphereMoment.grid p)))⁻¹ • SphereMoment.grid p))
  exact Quad.sum fun p => Quad.scale _ (Quad.scale _ (h _))

end

end SixTests
