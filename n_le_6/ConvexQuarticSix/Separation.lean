import ConvexQuarticSix.Normalization
import Mathlib.Analysis.LocallyConvex.Separation

/-! The cone of sums of squares of quadratic forms is closed; a tensor outside it is separated by a linear functional. -/

namespace SOSSeparation

open ConvexQuartic Finset

noncomputable section

set_option maxHeartbeats 1400000

variable {n : ℕ}

abbrev E (n : ℕ) := Fin n → ℝ

abbrev P (n : ℕ) := Fin n × Fin n

abbrev Bil (n : ℕ) := E n →ₗ[ℝ] E n →ₗ[ℝ] ℝ

def ei (i : Fin n) : E n := Pi.single i 1

def quad (b : P n → ℝ) : Bil n := Matrix.toBilin' (Matrix.of fun i j => b (i,j))

def evalQ (b : P n → ℝ) (x : E n) : ℝ := ∑ p, b p * (x p.1 * x p.2)

def evalS (b : P n → P n → ℝ) (x : E n) := ∑ a, evalQ (b a) x ^ 2

lemma quad_eq (b : P n → ℝ) (x : E n) : quad b x x = evalQ b x := by
  rw [quad,Matrix.toBilin'_apply,evalQ,Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [Matrix.of_apply]; ring

lemma evalS_sos (b : P n → P n → ℝ) : IsSOS (evalS b) :=
  IsSOS.of_fintype (fun i => quad (b i)) (by intro x; simp only [evalS,quad_eq])

lemma compress {f : E n → ℝ} (hf : IsSOS f) :
    ∃ q : P n → Bil n, ∀ x, f x = ∑ a, q a x x ^ 2 := by
  obtain ⟨m,q,hq⟩ := hf
  let A (a : Fin m) (p : P n) := q a (ei p.1) (ei p.2)
  let M := Matrix.of fun p s => ∑ a, A a p * A a s
  have he (v : P n → ℝ) : ∑ p, ∑ s, M p s * (v p * v s) =
      ∑ a, (∑ p, A a p * v p)^2 := by
    simp only [M,Matrix.of_apply,sum_mul,sq,mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin m)))]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun s _ => by ring
  have hs : M.IsSymm := by
    ext p s
    simp only [M,Matrix.transpose_apply,Matrix.of_apply]
    exact sum_congr rfl fun a _ => mul_comm _ _
  obtain ⟨b,hb⟩ := QT.psd_sq M hs fun v => by rw [he]; exact sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨fun a => quad (b a),fun x => ?_⟩
  simp only [quad_eq,evalQ,← hb,he,hq]
  refine sum_congr rfl fun a _ => ?_
  rw [bil_eval,Fintype.sum_prod_type]
  rfl

def coeff (q : Bil n) (p : P n) :=
  (q (ei p.1) (ei p.2) + q (ei p.2) (ei p.1)) / 2

lemma coeff_eval (q : Bil n) (x : E n) : evalQ (coeff q) x = q x x := by
  have h : (∑ i, ∑ j, q (ei j) (ei i) * (x i * x j)) = q x x := by
    rw [sum_comm,bil_eval]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold ei; ring
  have g : (∑ i, ∑ j, q (ei i) (ei j) * (x i * x j)) = q x x := (bil_eval q x).symm
  simp only [evalQ,Fintype.sum_prod_type,coeff,div_mul_eq_mul_div,add_mul,← sum_div,
    sum_add_distrib,h,g]; ring

def plus (p : P n) := ei p.1 + ei p.2

def minus (p : P n) := ei p.1 - ei p.2

lemma coeff_formula (q : Bil n) (p : P n) :
    4 * coeff q p = q (plus p) (plus p) - q (minus p) (minus p) := by
  simp only [coeff,plus,minus,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]; ring

def radius (f : E n → ℝ) (p : P n) := |f (plus p)| + |f (minus p)| + 2

def patch (f : E n → ℝ) : Set (E n → ℝ) :=
  {g | ∀ p : P n, g (plus p) < radius f p ∧ g (minus p) < radius f p}

def cap (f : E n → ℝ) : P n → P n → ℝ := fun _ => radius f

theorem closed_sos (n : ℕ) : IsClosed {f : E n → ℝ | IsSOS f} := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  have ho : IsOpen (patch f) := by
    simp only [patch,Set.ofPred_forall,Set.ofPred_and]
    exact isOpen_iInter_of_finite fun p => (isOpen_lt (continuous_apply _) continuous_const).inter
      (isOpen_lt (continuous_apply _) continuous_const)
  have hp : f ∈ patch f := by
    intro p
    unfold radius
    constructor <;> linarith [le_abs_self (f (plus p)),le_abs_self (f (minus p)),
      abs_nonneg (f (plus p)),abs_nonneg (f (minus p))]
  have he : Continuous (evalS (n:=n)) := by
    unfold evalS evalQ
    fun_prop
  have hK := (isCompact_Icc (a := -cap f) (b := cap f)).image he
  have hs : patch f ∩ {g : E n → ℝ | IsSOS g} ⊆ evalS '' Set.Icc (-cap f) (cap f) := by
    rintro g ⟨hg,hg'⟩
    obtain ⟨q,hq⟩ := compress hg'
    refine ⟨fun a => coeff (q a),?_,?_⟩
    · have hb (a : P n) (p : P n) : -radius f p ≤ coeff (q a) p ∧ coeff (q a) p ≤ radius f p := by
        have h (x : E n) : q a x x ^ 2 ≤ g x := by
          rw [hq]; exact single_le_sum (f := fun i => q i x x ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)
        have h1 := (h _).trans (hg p).1.le
        have h2 := (h _).trans (hg p).2.le
        have hr : 2 ≤ radius f p := by unfold radius; linarith [abs_nonneg (f (plus p)),abs_nonneg (f (minus p))]
        have k (z : ℝ) (hz : z^2 ≤ radius f p) : -radius f p ≤ z ∧ z ≤ radius f p := by
          constructor <;> nlinarith [sq_nonneg (z+1),sq_nonneg (z-1)]
        constructor <;> linarith [coeff_formula (q a) p,(k _ h1).1,(k _ h1).2,(k _ h2).1,(k _ h2).2]
      exact ⟨fun a p => (hb a p).1,fun a p => (hb a p).2⟩
    · funext x
      simp only [evalS,coeff_eval,hq]
  obtain ⟨b,_,rfl⟩ := (closure_minimal hs hK.isClosed) (ho.inter_closure ⟨hp,hf⟩)
  exact evalS_sos b

lemma mix {f g : E n → ℝ} (hf : IsSOS f) (hg : IsSOS g) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSOS (a • f + b • g) := by
  obtain ⟨k,u,hu⟩ := hf
  obtain ⟨l,v,hv⟩ := hg
  refine IsSOS.of_fintype (κ := Fin k ⊕ Fin l)
    (Sum.elim (fun i => Real.sqrt a • u i) (fun j => Real.sqrt b • v j)) ?_
  intro x
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,LinearMap.smul_apply,smul_eq_mul,
    Pi.add_apply,Pi.smul_apply,hu,hv,mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,mul_sum]

theorem separate {f : E n → ℝ} (hf : ¬IsSOS f) :
    ∃ L : (E n → ℝ) →ₗ[ℝ] ℝ, L f < 0 ∧ ∀ g, IsSOS g → 0 ≤ L g := by
  have hc : Convex ℝ {g : E n → ℝ | IsSOS g} :=
    fun _ hx _ hy _ _ ha hb _ => mix hx hy ha hb
  obtain ⟨L,r,hf',hr⟩ := geometric_hahn_banach_point_closed hc (closed_sos n) hf
  have hz : IsSOS (0 : E n → ℝ) := ⟨0,Fin.elim0,by simp⟩
  have h0 := hr _ hz
  rw [map_zero] at h0
  refine ⟨L.toLinearMap,hf'.trans h0,?_⟩
  intro g hg
  change 0 ≤ L g
  by_contra! h
  have he : 0 ≤ r / L g := div_nonneg_of_nonpos h0.le h.le
  have hv := hr _ (mix hg hz he (le_refl 0))
  rw [smul_zero,add_zero,map_smul,smul_eq_mul,div_mul_cancel₀ _ h.ne] at hv
  exact lt_irrefl _ hv

end

end SOSSeparation
