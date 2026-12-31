import ConvexQuarticSix.Contraction

/-! Values of the contraction diagrams that occur in the pairings. -/

set_option linter.unreachableTactic false

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

def z0 (T : Q6) (y : X) := E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) / 216

def z1 (T : Q6) (y : X) := E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2) / 36

def z2 (T : Q6) (y : X) := E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2) / 6

def z3 (T : Q6) (y : X) := E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) / 6

def z4 (T : Q6) (y : X) := E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) / 6

def z5 (T : Q6) (y : X) := E T (fun a b c => (d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) / 1

def z6 (T : Q6) (y : X) := E T (fun a b c => d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) / 1

def z7 (T : Q6) (y : X) := E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) / 1

def z8 (T : Q6) (y : X) := E T (fun a b c => (d y c)^4 * (d a b)^4) / 1

def z9 (T : Q6) (y : X) := E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c) / 1

def z10 (T : Q6) (y : X) := E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) / 1

def z11 (T : Q6) (y : X) := E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) / 1

def zs (T : Q6) (y : X) : Fin 12 → ℝ := ![z0 T y,z1 T y,z2 T y,z3 T y,z4 T y,z5 T y,z6 T y,z7 T y,z8 T y,z9 T y,z10 T y,z11 T y]

lemma zs0 (T : Q6) (hu : T.Normal 1) (y : X) : zs T y 0 = norm4 y := by
  change z0 T y = _
  rw [z0,e0 T hu];ring

lemma zs1 (T : Q6) (hu : T.Normal 1) (y : X) : zs T y 1 = poly T y := by
  change z1 T y = _
  rw [z1,e1 T hu];ring

lemma g0 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) = 216 * z0 T y := by
  unfold z0;ring

lemma g1 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a a)^2 * d b b * (d b c)^2 * d c c) = 36 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * (d a a)^2 * d b b) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => (d y y)^2 * (d a a)^2 * d b b * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g0 T hu y];ring

lemma g9 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2) = 6 * z2 T y := by
  unfold z2;ring

lemma g2 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b c)^4) = 6 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g9 T hu y

lemma g7 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c) = 36 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * d a a * (d b b)^2) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => (d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g0 T hu y];ring

lemma g3 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) = 36 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * d a a * (d a c)^2 * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g7 T hu y

lemma g4 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * d a a * (d a b)^2) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g3 T hu y];ring

lemma g5 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * d a a * d a b * d b b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => (d y y)^2 * d a a * d a b * d a c * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g3 T hu y];ring

lemma g10 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a b)^3 * d a c * d b c * d c c) = 1 * z2 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * (d a b)^3) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => (d y y)^2 * (d a b)^3 * d a c * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g9 T hu y];ring

lemma g6 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * d a b * d a c * (d b c)^3) = 1 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * (d a b)^3 * d a c * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g10 T hu y

lemma g8 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a a * (d a c)^2 * d b b * (d b c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g4 T hu y

lemma g11 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y y)^2 * (d a b)^2 * d b b) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => (d y y)^2 * (d a b)^2 * (d a c)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g3 T hu y];ring

lemma g12 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a b)^2 * (d a c)^2 * (d b c)^2) = 1 * z5 T y := by
  unfold z5;ring

lemma g13 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * d a b * (d a c)^3 * d b b * d b c) = 1 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * (d a b)^3 * d a c * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g10 T hu y

lemma g14 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y y)^2 * (d a c)^4 * (d b b)^2) = 6 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g9 T hu y

lemma g60 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c) = 36 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d a a)^2 * (d b b)^2) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a a)^2 * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g0 T hu y];ring

lemma g15 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) = 36 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g60 T hu y

lemma g16 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y a)^2 * d a a * d b b) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => d y y * (d y a)^2 * d a a * d b b * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g15 T hu y];ring

lemma g66 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * (d a b)^4 * d c c) = 1 * z2 T y := by
  have e := eliminate T hu (fun a b => d y y * (d a b)^4) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => d y y * (d y c)^2 * (d a b)^4 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * (d a b)^4 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g9 T hu y];ring

lemma g17 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * d a a * (d b c)^4) = 1 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a b)^4 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g66 T hu y

lemma g22 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y a)^2 * (d b b)^2) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g15 T hu y];ring

lemma g18 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g22 T hu y

lemma g19 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y a)^2 * (d a b)^2) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g18 T hu y];ring

lemma g20 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y a)^2 * d a b * d b b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => d y y * (d y a)^2 * d a b * d a c * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g18 T hu y];ring

lemma g67 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * (d a b)^3 * d a c * d b c) = 1 * z6 T y := by
  unfold z6;ring

lemma g21 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * d a b * d a c * (d b c)^3) = 1 * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a b)^3 * d a c * d b c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g67 T hu y

lemma g23 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y a)^2 * (d a c)^2 * d b b * (d b c)^2) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g19 T hu y

lemma g35 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d a a * (d b b)^2) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g15 T hu y];ring

lemma g24 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y c * d a a * d a c * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g35 T hu y

lemma g25 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d y b * d a a * d a b) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g26 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d y b * d a a * d b b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y a * d y b * d a a * d a c * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g28 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) = 6 * z3 T y := by
  unfold z3;ring

lemma g37 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * (d a b)^3 * d b c * d c c) = 1 * z3 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * (d a b)^3) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y a * d y c * (d a b)^3 * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g28 T hu y];ring

lemma g27 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a a * d a c * (d b c)^3) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y c * (d a b)^3 * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g37 T hu y

lemma g29 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) = 1 * z3 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d y b * (d a b)^2) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g28 T hu y];ring

lemma g30 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d y b * d a b * d b b) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => d y y * d y a * d y b * d a b * (d a c)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g58 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c) = 1 * z7 T y := by
  unfold z7;ring

lemma g31 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * d a b * (d a c)^2 * (d b c)^2) = 1 * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [es23 T,es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g58 T hu y

lemma g32 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y b * (d a c)^3 * d b b * d b c) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y c * (d a b)^3 * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g37 T hu y

lemma g33 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * d a a * d a b * d b b) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y a * d y c * d a a * d a b * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g57 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * (d a b)^3 * d a c * d c c) = 1 * z3 T y := by
  have e := eliminate T hu (fun a b => d y y * d y b * (d a b)^3) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y y * d y b * d y c * (d a b)^3 * d a c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g28 T hu y];ring

lemma g34 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * d a a * d a b * (d b c)^3) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y b * d y c * (d a b)^3 * d a c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g57 T hu y

lemma g36 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * d a a * d a c * d b b * (d b c)^2) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y b * d a a * d a b * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g25 T hu y

lemma g38 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y a * (d a b)^2 * d b b) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y y * d y a * d y c * (d a b)^2 * d a c * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g18 T hu y];ring

lemma g39 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * (d a b)^2 * d a c * (d b c)^2) = 1 * z7 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y b * d y c * (d a b)^2 * (d a c)^2 * d b c)) ?_ ?_
  · rw [es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g58 T hu y

lemma g40 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * d a b * (d a c)^2 * d b b * d b c) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g29 T hu y

lemma g41 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y a * d y c * (d a c)^3 * (d b b)^2) = 6 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g28 T hu y

lemma g42 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) = 36 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a a)^2 * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g60 T hu y

lemma g43 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y b)^2 * (d a a)^2) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g42 T hu y];ring

lemma g44 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y a)^2 * (d a c)^2 * (d b b)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g22 T hu y

lemma g45 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y b)^2 * d a a * d a b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g44 T hu y];ring

lemma g46 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y b)^2 * d a a * d b b) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => d y y * (d y b)^2 * d a a * (d a c)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g42 T hu y];ring

lemma g47 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * d a a * (d a c)^2 * (d b c)^2) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * (d b c)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g19 T hu y

lemma g48 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * (d y b)^2 * (d a b)^2) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g44 T hu y];ring

lemma g49 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * d a b * (d a c)^3 * d b c) = 1 * z6 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a b)^3 * d a c * d b c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g67 T hu y

lemma g50 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y b)^2 * (d a c)^4 * d b b) = 1 * z2 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y c)^2 * (d a b)^4 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g66 T hu y

lemma g51 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y b * (d a a)^2 * d b b) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g42 T hu y];ring

lemma g52 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * (d a a)^2 * (d b c)^3) = 6 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g28 T hu y

lemma g53 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y b * d a a * (d a b)^2) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g44 T hu y];ring

lemma g54 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d y b * d a a * d a b * d b b) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y y * d y b * d y c * d a a * d a b * d a c * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g55 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * d a a * d a b * d a c * (d b c)^2) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y a * d y b * (d a b)^2 * d a c * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g29 T hu y

lemma g56 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * d a a * (d a c)^2 * d b b * d b c) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y b * d y c * d a a * (d a b)^2 * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g53 T hu y

lemma g59 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * d y b * d y c * d a b * (d a c)^3 * d b b) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * d y b * d y c * (d a b)^3 * d a c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g57 T hu y

lemma g61 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * (d a a)^2 * d b b * (d b c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g43 T hu y

lemma g138 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => d y y * d a a * (d a b)^2 * d b b) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => d y y * (d y c)^2 * d a a * (d a b)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => (d y y)^2 * d a a * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g3 T hu y];ring

lemma g63 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * d a a * (d a b)^2 * (d b c)^2) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g48 T hu y

lemma g64 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * d a a * d a b * d a c * d b b * d b c) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y b)^2 * d a a * d a b * d a c * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g45 T hu y

lemma g65 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * d a a * (d a c)^2 * (d b b)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * (d b c)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g43 T hu y

lemma g68 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y y * (d y c)^2 * (d a b)^2 * (d a c)^2 * d b b) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y y * (d y b)^2 * (d a b)^2 * (d a c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g48 T hu y

lemma g69 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2) = 36 * z1 T y := by
  unfold z1;ring

lemma g70 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^4 * d b b * (d b c)^2 * d c c) = 6 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^4 * d b b) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^4 * d b b * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g69 T hu y];ring

lemma g137 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y c)^4 * (d a b)^4) = 1 * z8 T y := by
  unfold z8;ring

lemma g71 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^4 * (d b c)^4) = 1 * z8 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y c)^4 * (d a b)^4)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g137 T hu y

lemma g78 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y c * d a c * (d b b)^2 * d c c) = 6 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^3 * (d b b)^2) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => (d y a)^3 * d y c * d a c * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g69 T hu y];ring

lemma g72 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y b * d a b * d b b * (d c c)^2) = 6 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^3 * d y c * d a c * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g78 T hu y

lemma g73 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y b * d a b * (d b c)^2 * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^3 * d y b * d a b) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^3 * d y b * d a b * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^3 * d y b * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g72 T hu y];ring

lemma g74 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y b * d a c * d b b * d b c * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^3 * d y b * d b b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^3 * d y b * d a c * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^3 * d y b * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g72 T hu y];ring

lemma g134 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c) = 1 * z9 T y := by
  unfold z9;ring

lemma g75 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y b * d a c * (d b c)^3) = 1 * z9 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c)) ?_ ?_
  · rw [es12 T,es23 T,es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g134 T hu y

lemma g76 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y c * d a b * d b b * d b c * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^3 * d a b * d b b) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^3 * d y c * d a b * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^3 * d y b * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g72 T hu y];ring

lemma g77 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y c * d a b * (d b c)^3) = 1 * z9 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g134 T hu y

lemma g79 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^3 * d y c * d a c * d b b * (d b c)^2) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^3 * d y b * d a b * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g73 T hu y

lemma g92 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * d a a * (d b b)^2) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => (d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * d a a * (d b b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g15 T hu y];ring

lemma g80 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) = 6 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y c)^2 * d a a * (d b b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g92 T hu y

lemma g81 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * (d y b)^2 * d a a) (fun a b => b) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g80 T hu y];ring

lemma g82 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) = 6 * z4 T y := by
  unfold z4;ring

lemma g83 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) = 1 * z4 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * (d y b)^2 * d a b) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g82 T hu y];ring

lemma g84 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * (d y b)^2 * d b b) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a c)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g80 T hu y];ring

lemma g130 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2) = 1 * z10 T y := by
  unfold z10;ring

lemma g85 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a c)^2 * (d b c)^2) = 1 * z10 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2)) ?_ ?_
  · rw [es23 T,es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g130 T hu y

lemma g86 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * d y b * d a a * d b b) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^2 * d y b * d y c * d a a * d b b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g80 T hu y];ring

lemma g111 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) = 1 * z3 T y := by
  have e := eliminate T hu (fun a b => d y a * d y b * (d a b)^3) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^3 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * (d a b)^3 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g28 T hu y];ring

lemma g87 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * d a a * (d b c)^3) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^3 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g111 T hu y

lemma g88 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) = 1 * z4 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * d y b * (d a b)^2) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => (d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g82 T hu y];ring

lemma g89 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * d y b * d a b * d b b) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^3 * d y b * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g72 T hu y];ring

lemma g112 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c) = 1 * z11 T y := by
  unfold z11;ring

lemma g90 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * d a b * d a c * (d b c)^2) = 1 * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g112 T hu y

lemma g91 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * d y b * d y c * (d a c)^2 * d b b * d b c) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g88 T hu y

lemma g93 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * d a a * d b b * (d b c)^2) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * (d b c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g81 T hu y

lemma g94 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y a)^2 * (d a b)^2 * d b b) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => (d y a)^2 * (d y c)^2 * (d a b)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y a)^2 * (d a b)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g18 T hu y];ring

lemma g95 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * (d a b)^2 * (d b c)^2) = 1 * z10 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a b)^2 * (d a c)^2)) ?_ ?_
  · rw [es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g130 T hu y

lemma g96 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * d a b * d a c * d b b * d b c) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g83 T hu y

lemma g97 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y a)^2 * (d y c)^2 * (d a c)^2 * (d b b)^2) = 6 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g82 T hu y

lemma g98 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^3 * d a a * d a b * (d c c)^2) = 6 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^3 * d y c * d a c * (d b b)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g78 T hu y

lemma g99 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^3 * d a a * d a c * d b c * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => d y a * (d y b)^3 * d a a) (fun a b => a) (fun a b => b)
  have eq : E T (fun a b c => d y a * (d y b)^3 * d a a * d a c * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y a * (d y b)^3 * d a a * d a b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g98 T hu y];ring

lemma g100 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => d y a * (d y b)^3 * d a b) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => d y a * (d y b)^3 * d a b * (d a c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y a * (d y b)^3 * d a a * d a b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g98 T hu y];ring

lemma g101 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^3 * (d a c)^3 * d b c) = 1 * z9 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c)) ?_ ?_
  · rw [es23 T,es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g134 T hu y

lemma g102 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => d y a * (d y b)^2 * d a a * d a b) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => d y a * (d y b)^3 * d a a * d a b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g98 T hu y];ring

lemma g103 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y a * (d y b)^2 * d a a * d b b) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a c * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * d a a * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g80 T hu y];ring

lemma g104 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a c * (d b c)^2) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * d y b * d y c * (d a b)^2 * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g88 T hu y

lemma g105 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) = 1 * z4 T y := by
  have e := eliminate T hu (fun a b => d y a * (d y b)^2 * (d a b)^2) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g82 T hu y];ring

lemma g106 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * d a b * (d a c)^2 * d b c) = 1 * z11 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^2 * d a c * d b c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g112 T hu y

lemma g107 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y b)^2 * d y c * (d a c)^3 * d b b) = 1 * z3 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * d y b * (d y c)^2 * (d a b)^3 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g111 T hu y

lemma g108 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => d y a * d y b * d a a * d a b * d b b) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => d y a * d y b * (d y c)^2 * d a a * d a b * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * d y a * d y b * d a a * d a b * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g24 T hu y];ring

lemma g109 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * d a a * d a b * (d b c)^2) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g105 T hu y

lemma g110 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * d a a * d a c * d b b * d b c) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^2 * d y c * d a a * d a b * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g102 T hu y

lemma g113 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * d y b * (d y c)^2 * d a b * (d a c)^2 * d b b) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^2 * d y c * (d a b)^2 * d a c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g105 T hu y

lemma g114 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y c)^3 * d a a * d a b * d b b * d b c) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^3 * d a a * d a c * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g99 T hu y

lemma g118 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^4 * (d a a)^2 * (d c c)^2) = 36 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2)) ?_ ?_
  · rw [es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g69 T hu y

lemma g121 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^3 * d y c * (d a a)^2 * d b c * d c c) = 6 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y b)^3 * (d a a)^2) (fun a b => y) (fun a b => b)
  have eq : E T (fun a b c => (d y b)^3 * d y c * (d a a)^2 * d b c * d c c) = (1/6:ℝ) * E T (fun a b c => (d y b)^4 * (d a a)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g118 T hu y];ring

lemma g115 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y c)^3 * d a a * d a c * (d b b)^2) = 6 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^3 * d y c * (d a a)^2 * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g121 T hu y

lemma g116 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y c)^3 * (d a b)^3 * d b c) = 1 * z9 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c)) ?_ ?_
  · rw [es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g134 T hu y

lemma g117 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y a * (d y c)^3 * (d a b)^2 * d a c * d b b) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^3 * d a b * (d a c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g100 T hu y

lemma g119 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^4 * d a a * (d a c)^2 * d c c) = 6 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y b)^4 * d a a) (fun a b => a) (fun a b => a)
  have eq : E T (fun a b c => (d y b)^4 * d a a * (d a c)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => (d y b)^4 * (d a a)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g118 T hu y];ring

lemma g120 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^4 * (d a c)^4) = 1 * z8 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y c)^4 * (d a b)^4)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g137 T hu y

lemma g122 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^3 * d y c * d a a * d a b * d a c * d c c) = 1 * z1 T y := by
  have e := eliminate T hu (fun a b => (d y b)^3 * d a a * d a b) (fun a b => y) (fun a b => a)
  have eq : E T (fun a b c => (d y b)^3 * d y c * d a a * d a b * d a c * d c c) = (1/6:ℝ) * E T (fun a b c => d y a * (d y b)^3 * d a a * d a b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g98 T hu y];ring

lemma g123 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^3 * d y c * d a a * (d a c)^2 * d b c) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^3 * d y b * d a b * (d b c)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g73 T hu y

lemma g124 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^3 * d y c * d a b * (d a c)^3) = 1 * z9 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y b * (d y c)^3 * (d a b)^3 * d a c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g134 T hu y

lemma g125 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) = 6 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y b)^2 * (d a a)^2 * d b b) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * d b b * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * (d a a)^2 * d b b * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g42 T hu y];ring

lemma g126 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * (d a a)^2 * (d b c)^2) = 6 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y b)^2 * (d a b)^2 * (d c c)^2)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g82 T hu y

lemma g127 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) = 1 * z0 T y := by
  have e := eliminate T hu (fun a b => (d y b)^2 * d a a * (d a b)^2) (fun a b => y) (fun a b => y)
  have eq : E T (fun a b c => (d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c) = (1/6:ℝ) * E T (fun a b c => d y y * (d y b)^2 * d a a * (d a b)^2 * (d c c)^2) := by
    refine Eq.trans ?_ (Eq.trans e ?_)
    · apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
    · apply congrArg (fun v : ℝ => 1/6 * v);apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
      all_goals ring
  rw [eq,g44 T hu y];ring

lemma g128 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * d a a * d a b * d a c * d b c) = 1 * z4 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^2 * (d y b)^2 * d a b * d a c * d b c * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g83 T hu y

lemma g129 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y b)^2 * (d y c)^2 * d a a * (d a c)^2 * d b b) = 1 * z0 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^2 * (d y c)^2 * d a a * (d a b)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g127 T hu y

lemma g131 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y b * (d y c)^3 * (d a a)^2 * d b b * d b c) = 6 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^3 * d y c * (d a a)^2 * d b c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g121 T hu y

lemma g132 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y b * (d y c)^3 * d a a * (d a b)^2 * d b c) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => d y a * (d y b)^3 * d a b * (d a c)^2 * d c c)) ?_ ?_
  · rw [es12 T,es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g100 T hu y

lemma g133 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => d y b * (d y c)^3 * d a a * d a b * d a c * d b b) = 1 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^3 * d y c * d a a * d a b * d a c * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g122 T hu y

lemma g135 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y c)^4 * (d a a)^2 * (d b b)^2) = 36 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y a)^4 * (d b b)^2 * (d c c)^2)) ?_ ?_
  · rw [es23 T,es12 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g69 T hu y

lemma g136 (T : Q6) (hu : T.Normal 1) (y : X) :
    E T (fun a b c => (d y c)^4 * d a a * (d a b)^2 * d b b) = 6 * z1 T y := by
  refine Eq.trans (b:=E T (fun a b c => (d y b)^4 * d a a * (d a c)^2 * d c c)) ?_ ?_
  · rw [es23 T]
    all_goals apply congrArg (E T); funext a b c; try simp only [dc a y,dc b y,dc b a,dc c y,dc c a,dc c b]
    all_goals ring
  exact g119 T hu y

end

end S6
