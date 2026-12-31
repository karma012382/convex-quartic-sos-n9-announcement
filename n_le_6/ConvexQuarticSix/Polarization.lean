import ConvexQuarticSix.Reduction

/-! Polarised evaluation of the sphere functional and directional derivatives. -/

namespace S6

open SixTests SOSSeparation Finset ConvexQuartic

noncomputable section

set_option maxHeartbeats 2900000

set_option maxRecDepth 7000

def d (u x : X) := ∑ i, u i * x i

lemma dc (u x : X) : d u x = d x u := sum_congr rfl fun _ _ => mul_comm _ _

@[simp] lemma db (x : X) (i : I) : d (ei i) x = x i := by simp [d,ei,Pi.single_apply]

@[simp] lemma de (x : X) (i : I) : d x (ei i) = x i := by rw [dc,db]

lemma da (x y z : X) : d (x+y) z = d x z + d y z := by simp [d,add_mul,sum_add_distrib]

lemma ds (x y z : X) : d (x-y) z = d x z - d y z := by simp [d,sub_mul,sum_sub_distrib]

lemma dar (x y z : X) : d x (y+z) = d x y + d x z := by simp [d,mul_add,sum_add_distrib]

lemma dsr (x y z : X) : d x (y-z) = d x y - d x z := by simp [d,mul_sub,sum_sub_distrib]

lemma dl (c : ℝ) (x y : X) : d (c • x) y = c * d x y := by
  simp only [d,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]

lemma dr (c : ℝ) (x y : X) : d x (c • y) = c * d x y := by rw [dc,dl,dc]

abbrev D := Dual 6

lemma avadd {α : Type} (M : (α → ℝ) →ₗ[ℝ] ℝ) (f g : α → ℝ) :
    M (fun x => f x + g x) = M f + M g := map_add M f g

lemma avsub {α : Type} (M : (α → ℝ) →ₗ[ℝ] ℝ) (f g : α → ℝ) :
    M (fun x => f x - g x) = M f - M g := map_sub M f g

lemma avl {α : Type} (M : (α → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (f : α → ℝ) :
    M (fun x => c * f x) = c * M f := map_smul M c f

lemma avr {α : Type} (M : (α → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (f : α → ℝ) :
    M (fun x => f x * c) = M f * c := by simp_rw [mul_comm _ c]; rw [avl]

lemma avsum {α ι : Type} [Fintype ι] (M : (α → ℝ) →ₗ[ℝ] ℝ) (f : α → ι → ℝ) :
    M (fun x => ∑ i, f x i) = ∑ i, M (fun x => f x i) := by
  rw [← map_sum]; congr 1; funext x; simp [Finset.sum_apply]

def ev (x : X) : D := LinearMap.proj x

def pair (x y : X) : D :=
  (1/12:ℝ) • (ev (x+y) + ev (x-y) - (2:ℝ) • ev x - (2:ℝ) • ev y)

def four (x y z t : X) : D :=
  (1/8:ℝ) • (pair (x+y) (z+t) + pair (x-y) (z-t) -
    (2:ℝ) • (pair x z + pair x t + pair y z + pair y t))

def M (T : Q6) : D := ∑ i, ∑ j, ∑ k, ∑ l,
    T.f (ei i) (ei j) (ei k) (ei l) • four (ei i) (ei j) (ei k) (ei l)

lemma ev_eq (x : X) (f : X → ℝ) : ev x f = f x := rfl

lemma pair_eq (a b x : X) :
    pair a b (fun u => d u x ^ 4) = d a x ^ 2 * d b x ^ 2 := by
  simp only [pair,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,ev_eq,da,ds]; ring

lemma four_eq (a b c e x : X) :
    four a b c e (fun u => d u x ^ 4) = d a x * d b x * d c x * d e x := by
  simp only [four,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,pair_eq,da,ds]; ring

lemma diag (T : Q6) (x : X) : M T (fun u => d u x ^ 4) = T.f x x x x := by
  simp only [M,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,four_eq,db]
  conv_rhs => rw [T.expand12]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [T.expand34]
  simp only [mul_sum]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by unfold ei;ring

lemma pairT (T : Q6) (x y : X) :
    M T (fun u => d u x ^ 2 * d u y ^ 2) = T.f x x y y := by
  have h := PairForm.fourth T x y
  unfold PairForm.B at h
  have E (u : X) : d u (x+y)^4 + d u (x-y)^4 =
      2 * (d u x^4 + d u y^4 + 6 * (d u x^2*d u y^2)) := by rw [dar,dsr]; ring
  have he := congrArg (M T) (funext E)
  simp only [avadd,avl,diag] at he
  linarith

theorem moment4 (T : Q6) (x y z t : X) :
    M T (fun u => d u x * d u y * d u z * d u t) = T.f x y z t := by
  have E (u : X) : d u (x+y)^2*d u (z+t)^2 + d u (x-y)^2*d u (z-t)^2 =
      2 * (d u x^2*d u z^2 + d u y^2*d u z^2 + d u x^2*d u t^2 + d u y^2*d u t^2 +
        4 * (d u x*d u y*d u z*d u t)) := by simp only [dar,dsr];ring
  have he := congrArg (M T) (funext E)
  simp only [avadd,avl,pairT] at he
  linarith [T.two x y z t]

lemma moment2 (T : Q6) (hu : T.Normal 1) (x y : X) :
    M T (fun u => d u u * d u x * d u y) = d x y := by
  have h (i j : I) : M T (fun u => d u u * u i * u j) = if i = j then 1 else 0 := by
    rw [← hu i j]
    have e (u : X) : d u u * u i * u j = ∑ k, d u (ei k) * d u (ei k) * d u (ei i) * d u (ei j) :=
      by simp only [d,sum_mul,ei,Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    simp only [e,avsum,moment4,ei]
  have e (u : X) : d u u * d u x * d u y = ∑ i, ∑ j, (x i*y j) * (d u u * u i * u j) := by
    unfold d
    rw [mul_assoc, sum_mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [e,avsum,avl,h]
  simp [d,mul_ite]

lemma mass (T : Q6) (hu : T.Normal 1) : M T (fun u => d u u ^ 2) = 6 := by
  have e (u : X) : d u u ^ 2 = ∑ i, d u u * d u (ei i) * d u (ei i) := by
    simp only [de,mul_assoc,← mul_sum,← show d u u = ∑ i, u i*u i from rfl,sq]
  simp only [e,avsum,moment2 T hu]
  simp only [de]
  norm_num [ei,I]

lemma commute (T : Q6) (L : D) (g : X → X → ℝ) :
    M T (fun u => L (g u)) = L (fun x => M T (fun u => g u x)) := by
  simp only [M,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,four,pair,
    LinearMap.add_apply,LinearMap.sub_apply,ev_eq,avsum,avl,avsub,avadd]

end

end S6
