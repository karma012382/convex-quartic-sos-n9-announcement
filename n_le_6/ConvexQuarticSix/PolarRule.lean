import ConvexQuarticSix.Polarization

/-! The polarisation functional and the identities that determine it on fourth-order terms. -/

namespace S6

open SixTests SOSSeparation Finset ConvexQuartic

noncomputable section

structure Rule (T : Q6) where
  op : D
  diag : ∀ x : X, op (fun u => d u x ^ 4) = T.f x x x x
  fourth : ∀ x y z t : X, op (fun u => d u x * d u y * d u z * d u t) = T.f x y z t
  second : T.Normal 1 → ∀ x y : X, op (fun u => d u u * d u x * d u y) = d x y
  mass : T.Normal 1 → op (fun u => d u u ^ 2) = 6
  swap : ∀ (L : D) (g : X → X → ℝ), op (fun u => L (g u)) = L (fun x => op (fun u => g u x))

opaque rule (T : Q6) : Rule T := ⟨M T,diag T,moment4 T,moment2 T,mass T,commute T⟩

def A (T : Q6) : D := (rule T).op

lemma A4 (T : Q6) (x y z t : X) : A T (fun u => d u x * d u y * d u z * d u t) = T.f x y z t :=
  (rule T).fourth x y z t

lemma A2 (T : Q6) (hu : T.Normal 1) (x y : X) : A T (fun u => d u u * d u x * d u y) = d x y :=
  (rule T).second hu x y

lemma A0 (T : Q6) (hu : T.Normal 1) : A T (fun u => d u u ^ 2) = 6 := (rule T).mass hu

lemma Ad (T : Q6) (x : X) : A T (fun u => d u x ^ 4) = T.f x x x x := (rule T).diag x

lemma Ac (T : Q6) (L : D) (g : X → X → ℝ) :
    A T (fun u => L (g u)) = L (fun x => A T (fun u => g u x)) := (rule T).swap L g

end

end S6
