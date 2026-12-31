import ConvexQuarticSix.Polarization

/-! Integration by parts for the sphere functional. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 1800000

set_option maxRecDepth 8000

abbrev Exp := I → ℕ

def inc (a : Exp) (i : I) := a + Pi.single i 1

def dec (a : Exp) (i : I) := a - Pi.single i 1

lemma incM (a : Exp) (i : I) (x : X) : mon (inc a i) x = x i * mon a x := by
  simp only [mon,inc,Pi.add_apply,pow_add,prod_mul_distrib]
  rw [mul_comm]; congr 1
  rw [prod_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

lemma incD (a : Exp) (i : I) : deg (inc a i) = deg a+1 := by simp [inc,deg,Pi.single_apply,sum_add_distrib]

lemma incdec (a : Exp) (i : I) (h : 0 < a i) : inc (dec a i) i = a := by
  ext j; by_cases hj : j=i
  · subst j; simp [inc,dec,Nat.sub_add_cancel h]
  · simp [inc,dec,Pi.single_eq_of_ne hj]

lemma decinc (a : Exp) (i : I) : dec (inc a i) i = a := by ext j; simp [dec,inc]

lemma incW (a : Exp) (i : I) : wick (inc a i) = (a i:ℝ)*wick (dec a i) := by
  by_cases h : 0 < a i
  · have e : inc a i = more (dec a i) i := by
      conv_lhs => rw [← incdec a i h]
      ext j; by_cases k : j = i
      · subst j; simp [inc,more,Nat.add_assoc]
      · simp [inc,more,Pi.single_eq_of_ne k]
    rw [e,more_wick]
    have k := congrArg (fun b : Exp => (b i:ℝ)) (incdec a i h)
    simp only [inc,Pi.add_apply,Pi.single_eq_same,Nat.cast_add,Nat.cast_one] at k
    rw [k]
  · have e : a i = 0 := by omega
    rw [e,Nat.cast_zero,zero_mul]
    exact prod_eq_zero (mem_univ i) (by simp [inc,e,moment])

def der (a : Exp) (v x : X) := ∑ i, v i * ((a i:ℝ)*mon (dec a i) x)

lemma diff_inc (a : Exp) (v x : X) (j : I) :
    der (inc a j) v x = v j * mon a x + x j * der a v x := by
  unfold der
  rw [← Fintype.sum_ite_eq j (fun i => v i * mon a x),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i=j
  · subst i; rw [decinc]
    by_cases h : 0 < a j
    · have g : x j * mon (dec a j) x = mon a x := by rw [← incM,incdec a j h]
      simp only [inc,Pi.add_apply,Pi.single_eq_same,Nat.cast_add,Nat.cast_one,ite_true]
      linear_combination -(v j * (a j:ℝ))*g
    · have h' : a j = 0 := by omega
      simp [inc,h']
  · have h : dec (inc a j) i = inc (dec a i) j := by
      ext k; by_cases hki : k=i
      · subst k; simp [inc,dec,Pi.single_eq_of_ne hi]
      · simp [inc,dec,Pi.single_eq_of_ne hki]
    rw [h,incM]
    simp only [inc,Pi.add_apply,Pi.single_eq_of_ne hi,add_zero,ite_eq_right (Ne.symm hi)]
    ring

inductive Jet (v : X) (k : ℕ) : (X → ℝ) → (X → ℝ) → Prop
  | mono (a : Exp) (h : deg a = k) : Jet v k (mon a) (der a v)
  | scale (c : ℝ) {f g} : Jet v k f g → Jet v k (fun x => c*f x) (fun x => c*g x)
  | total {f g : X → I → ℝ} : (∀ i, Jet v k (fun x => f x i) (fun x => g x i)) →
      Jet v k (fun x => ∑ i, f x i) (fun x => ∑ i, g x i)

lemma Jet.one (v : X) : Jet v 0 (fun _ => 1) (fun _ => 0) := by
  convert Jet.mono (v:=v) (k:=0) (0:Exp) (by simp [deg]) using 1 <;> funext x <;> simp [mon,der]

lemma Jet.coord {v : X} {k : ℕ} {f g} (h : Jet v k f g) (j : I) :
    Jet v (k+1) (fun x => x j*f x) (fun x => v j*f x + x j*g x) := by
  induction h with
  | mono a ha =>
    convert Jet.mono (v:=v) (k:=k+1) (inc a j) (by rw [incD,ha]) using 1 <;> funext x <;> simp only [incM,diff_inc]
  | scale c _ ih =>
    convert Jet.scale c ih using 1 <;> funext x <;> ring
  | @total f g _ ih =>
    simp only [mul_sum,← sum_add_distrib]
    exact Jet.total ih

lemma Jet.form {v : X} {k : ℕ} {f g} (h : Jet v k f g) (a : X) :
    Jet v (k+1) (fun x => d a x*f x) (fun x => d a v*f x + d a x*g x) := by
  simp only [d,sum_mul,← sum_add_distrib,mul_assoc,← mul_add]
  exact Jet.total fun i => Jet.scale (a i) (h.coord i)

lemma partsMono (a : Exp) (m : ℕ) (hm : m < 8) (hd : deg a = 2*m+1) (v : X) :
    (6+2*(m:ℝ))*sphere 6 (fun x => d v x*mon a x) = sphere 6 (der a v) := by
  have e : (fun x => d v x * mon a x) = fun x => ∑ i, v i * mon (inc a i) x := by
    funext x; simp only [d,sum_mul,incM,mul_assoc]
  rw [e]; unfold der
  simp only [avsum,avl,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [wick16 (inc a i) (m+1) (by omega) (by rw [incD,hd];omega),incW]
  by_cases h : 0 < a i
  · have hdec : deg (dec a i) = 2*m := by
      have hx := incD (dec a i) i; rw [incdec a i h,hd] at hx;omega
    rw [wick16 _ m hm.le hdec,show 8-m = (8-(m+1))+1 by omega,rise,
      show 6+2*m+2 = 6+2*(m+1) by omega]
    push_cast; ring
  · simp [show a i = 0 by omega]

theorem parts {v : X} {m : ℕ} (hm : m < 8) {f g} (h : Jet v (2*m+1) f g) :
    (6+2*(m:ℝ))*sphere 6 (fun x => d v x*f x) = sphere 6 g := by
  induction h with
  | mono a ha => exact partsMono a m hm ha v
  | @scale c f g _ ih =>
    simp_rw [mul_left_comm (d v _) c]
    rw [avl,avl,← ih];ring
  | @total f g _ ih =>
    simp only [mul_sum,avsum]
    exact sum_congr rfl fun i _ => ih i

end

end S6
