import ConvexQuarticSix.UpperEntries

/-! Every entry of the second upper block. -/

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

lemma mv_0_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 0 0 = SixTests.dot ![1,-1,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [v_0_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mv_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 1 0 = SixTests.dot ![0,1,0,0,-1,0,0,0,0,0,0,0] (zs T y) := by
  rw [v_1_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mv_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairV T y 1 1 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,-1,0] (zs T y) := by
  rw [v_1_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma vmatline0 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 2) :
    pairV T y 0 j = SixTests.dot (vmat 0 j) (zs T y) := by
  fin_cases j
  · exact mv_0_0 T hu y
  · exact (symV T y 0 1).trans (mv_1_0 T hu y)

lemma vmatline1 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 2) :
    pairV T y 1 j = SixTests.dot (vmat 1 j) (zs T y) := by
  fin_cases j
  · exact mv_1_0 T hu y
  · exact mv_1_1 T hu y

theorem vmat_entry (T : Q6) (hu : T.Normal 1) (y : X) (i j : Fin 2) :
    pairV T y i j = SixTests.dot (vmat i j) (zs T y) := by
  fin_cases i
  · exact vmatline0 T hu y j
  · exact vmatline1 T hu y j

end

end S6
