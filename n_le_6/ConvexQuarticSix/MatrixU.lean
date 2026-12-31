import ConvexQuarticSix.UpperEntries

/-! Every entry of the first upper block. -/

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

lemma mu_0_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 0 0 = SixTests.dot ![0,0,0,1,0,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_0_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 1 0 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_1_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 1 1 = SixTests.dot ![0,0,0,1,0,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_1_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_2_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 0 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_2_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_2_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 1 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_2_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_2_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 2 2 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_2_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_3_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 0 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_3_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_3_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 1 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,0,-1] (zs T y) := by
  rw [u_3_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_3_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 2 = SixTests.dot ![0,0,0,0,1,0,0,0,0,0,-1,0] (zs T y) := by
  rw [u_3_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_3_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 3 3 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_3_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_4_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 0 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_4_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_4_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 1 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_4_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_4_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 2 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_4_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_4_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 3 = SixTests.dot ![0,0,0,1,0,0,0,-1,0,0,0,0] (zs T y) := by
  rw [u_4_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma mu_4_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairU T y 4 4 = SixTests.dot ![0,0,1,0,0,-1,0,0,0,0,0,0] (zs T y) := by
  rw [u_4_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma umatline0 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 5) :
    pairU T y 0 j = SixTests.dot (umat 0 j) (zs T y) := by
  fin_cases j
  · exact mu_0_0 T hu y
  · exact (symU T y 0 1).trans (mu_1_0 T hu y)
  · exact (symU T y 0 2).trans (mu_2_0 T hu y)
  · exact (symU T y 0 3).trans (mu_3_0 T hu y)
  · exact (symU T y 0 4).trans (mu_4_0 T hu y)

lemma umatline1 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 5) :
    pairU T y 1 j = SixTests.dot (umat 1 j) (zs T y) := by
  fin_cases j
  · exact mu_1_0 T hu y
  · exact mu_1_1 T hu y
  · exact (symU T y 1 2).trans (mu_2_1 T hu y)
  · exact (symU T y 1 3).trans (mu_3_1 T hu y)
  · exact (symU T y 1 4).trans (mu_4_1 T hu y)

lemma umatline2 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 5) :
    pairU T y 2 j = SixTests.dot (umat 2 j) (zs T y) := by
  fin_cases j
  · exact mu_2_0 T hu y
  · exact mu_2_1 T hu y
  · exact mu_2_2 T hu y
  · exact (symU T y 2 3).trans (mu_3_2 T hu y)
  · exact (symU T y 2 4).trans (mu_4_2 T hu y)

lemma umatline3 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 5) :
    pairU T y 3 j = SixTests.dot (umat 3 j) (zs T y) := by
  fin_cases j
  · exact mu_3_0 T hu y
  · exact mu_3_1 T hu y
  · exact mu_3_2 T hu y
  · exact mu_3_3 T hu y
  · exact (symU T y 3 4).trans (mu_4_3 T hu y)

lemma umatline4 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 5) :
    pairU T y 4 j = SixTests.dot (umat 4 j) (zs T y) := by
  fin_cases j
  · exact mu_4_0 T hu y
  · exact mu_4_1 T hu y
  · exact mu_4_2 T hu y
  · exact mu_4_3 T hu y
  · exact mu_4_4 T hu y

theorem umat_entry (T : Q6) (hu : T.Normal 1) (y : X) (i j : Fin 5) :
    pairU T y i j = SixTests.dot (umat i j) (zs T y) := by
  fin_cases i
  · exact umatline0 T hu y j
  · exact umatline1 T hu y j
  · exact umatline2 T hu y j
  · exact umatline3 T hu y j
  · exact umatline4 T hu y j

end

end S6
