import ConvexQuarticSix.Entry
import ConvexQuarticSix.SphereEntries0
import ConvexQuarticSix.SphereEntries1
import ConvexQuarticSix.SphereEntries2
import ConvexQuarticSix.SphereEntries3
import ConvexQuarticSix.SphereEntries4
import ConvexQuarticSix.SphereEntries5
import ConvexQuarticSix.SphereEntries6
import ConvexQuarticSix.SphereEntries7
import ConvexQuarticSix.SphereEntries8
import ConvexQuarticSix.SphereEntries9
import ConvexQuarticSix.SphereEntries10
import ConvexQuarticSix.SphereEntries11
import ConvexQuarticSix.SphereEntries12

/-! Every entry of the sphere block. -/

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

lemma ms_0_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 0 0 = SixTests.dot ![10160640,1935360,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_0_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_1_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 1 0 = SixTests.dot ![29030400,0,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_1_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_1_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 1 1 = SixTests.dot ![174182400,0,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_1_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_2_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 0 = SixTests.dot ![8709120,5806080,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_2_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_2_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 1 = SixTests.dot ![29030400,0,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_2_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_2_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 2 2 = SixTests.dot ![9676800,19353600,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_2_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_3_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 0 = SixTests.dot ![3304800,1140480,25920,414720,622080,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_3_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_3_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 1 = SixTests.dot ![10160640,0,138240,1105920,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_3_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_3_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 2 = SixTests.dot ![2799360,2280960,0,414720,1244160,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_3_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_3_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 3 3 = SixTests.dot ![997272,469152,19440,311040,466560,5184,41472,124416,1728,55296,62208,248832] (zs T y) := by
  rw [s_3_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_4_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 0 = SixTests.dot ![2799360,2280960,0,414720,1244160,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_4_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_4_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 1 = SixTests.dot ![10160640,0,0,1935360,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_4_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_4_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 2 = SixTests.dot ![2177280,2903040,0,483840,2903040,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_4_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_4_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 3 = SixTests.dot ![835920,781920,4320,293760,777600,0,34560,103680,2880,92160,103680,414720] (zs T y) := by
  rw [s_4_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_4_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 4 4 = SixTests.dot ![641520,933120,0,298080,1321920,0,0,77760,0,103680,155520,777600] (zs T y) := by
  rw [s_4_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 0 = SixTests.dot ![10160640,0,138240,1105920,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_5_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 1 = SixTests.dot ![60963840,0,1935360,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_5_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 2 = SixTests.dot ![10160640,0,0,1935360,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_5_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 3 = SixTests.dot ![3304800,0,112320,898560,0,34560,138240,414720,0,0,0,0] (zs T y) := by
  rw [s_5_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 4 = SixTests.dot ![3304800,0,25920,1347840,0,0,207360,622080,0,0,0,0] (zs T y) := by
  rw [s_5_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_5_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 5 5 = SixTests.dot ![19828800,0,1710720,0,0,622080,0,0,0,0,0,0] (zs T y) := by
  rw [s_5_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 0 = SixTests.dot ![3386880,6773760,0,0,1935360,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_6_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 1 = SixTests.dot ![29030400,0,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_6_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 2 = SixTests.dot ![2903040,5806080,0,0,5806080,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_6_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 3 = SixTests.dot ![1101600,2203200,8640,69120,1140480,0,69120,0,17280,276480,207360,414720] (zs T y) := by
  rw [s_6_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 4 = SixTests.dot ![933120,1866240,0,138240,2280960,0,0,0,0,276480,414720,829440] (zs T y) := by
  rw [s_6_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 5 = SixTests.dot ![10160640,0,138240,0,0,0,1105920,0,0,0,0,0] (zs T y) := by
  rw [s_6_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_6_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 6 6 = SixTests.dot ![3386880,0,0,0,6773760,0,0,0,0,0,1935360,0] (zs T y) := by
  rw [s_6_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 0 = SixTests.dot ![2799360,2280960,0,414720,1244160,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_7_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 1 = SixTests.dot ![10160640,0,0,1935360,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_7_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 2 = SixTests.dot ![3386880,6773760,0,0,1935360,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_7_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 3 = SixTests.dot ![835920,781920,4320,293760,777600,0,34560,103680,2880,92160,103680,414720] (zs T y) := by
  rw [s_7_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 4 = SixTests.dot ![641520,933120,0,298080,1321920,0,0,77760,0,103680,155520,777600] (zs T y) := by
  rw [s_7_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 5 = SixTests.dot ![3304800,0,25920,1347840,0,0,207360,622080,0,0,0,0] (zs T y) := by
  rw [s_7_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 6 = SixTests.dot ![933120,1866240,0,138240,2280960,0,0,0,0,276480,414720,829440] (zs T y) := by
  rw [s_7_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_7_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 7 7 = SixTests.dot ![1101600,2203200,8640,69120,1140480,0,69120,0,17280,276480,207360,414720] (zs T y) := by
  rw [s_7_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 0 = SixTests.dot ![2177280,2903040,0,483840,2903040,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_8_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 1 = SixTests.dot ![8709120,0,0,5806080,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_8_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 2 = SixTests.dot ![2903040,5806080,0,0,5806080,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_8_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 3 = SixTests.dot ![641520,933120,0,298080,1321920,0,0,77760,0,103680,155520,777600] (zs T y) := by
  rw [s_8_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 4 = SixTests.dot ![466560,933120,0,311040,1866240,0,0,0,0,0,0,1866240] (zs T y) := by
  rw [s_8_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 5 = SixTests.dot ![2799360,0,0,2695680,0,0,0,1244160,0,0,0,0] (zs T y) := by
  rw [s_8_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 6 = SixTests.dot ![725760,1451520,0,483840,2903040,0,0,0,0,0,0,2903040] (zs T y) := by
  rw [s_8_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 7 = SixTests.dot ![933120,1866240,0,138240,2280960,0,0,0,0,276480,414720,829440] (zs T y) := by
  rw [s_8_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_8_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 8 8 = SixTests.dot ![725760,1451520,0,483840,2903040,0,0,0,0,0,0,2903040] (zs T y) := by
  rw [s_8_8 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 0 = SixTests.dot ![2799360,829440,103680,1244160,1244160,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_9_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 1 = SixTests.dot ![8709120,0,483840,2903040,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_9_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 2 = SixTests.dot ![2177280,1935360,0,1451520,2903040,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_9_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 3 = SixTests.dot ![835920,354240,36720,475200,544320,12960,86400,259200,2880,92160,103680,414720] (zs T y) := by
  rw [s_9_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 4 = SixTests.dot ![699840,622080,19440,388800,699840,0,116640,233280,12960,259200,233280,699840] (zs T y) := by
  rw [s_9_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 5 = SixTests.dot ![2799360,0,194400,1270080,0,77760,259200,777600,0,0,0,0] (zs T y) := by
  rw [s_9_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 6 = SixTests.dot ![933120,1866240,34560,207360,829440,0,207360,0,69120,829440,414720,829440] (zs T y) := by
  rw [s_9_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 7 = SixTests.dot ![641520,648000,0,531360,1166400,0,51840,233280,0,103680,155520,777600] (zs T y) := by
  rw [s_9_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 8 = SixTests.dot ![466560,725760,0,449280,1451520,0,0,207360,0,276480,414720,1451520] (zs T y) := by
  rw [s_9_8 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_9_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 9 9 = SixTests.dot ![641520,233280,45360,544320,544320,38880,181440,622080,0,103680,155520,777600] (zs T y) := by
  rw [s_9_9 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 0 = SixTests.dot ![2177280,1935360,0,1451520,2903040,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_10_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 1 = SixTests.dot ![8709120,0,0,5806080,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_10_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 2 = SixTests.dot ![967680,3870720,0,1935360,7741440,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_10_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 3 = SixTests.dot ![641520,648000,0,531360,1166400,0,51840,233280,0,103680,155520,777600] (zs T y) := by
  rw [s_10_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 4 = SixTests.dot ![466560,725760,0,449280,1451520,0,0,207360,0,276480,414720,1451520] (zs T y) := by
  rw [s_10_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 5 = SixTests.dot ![2799360,0,0,2419200,0,0,276480,1244160,0,0,0,0] (zs T y) := by
  rw [s_10_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 6 = SixTests.dot ![725760,1451520,0,483840,1935360,0,0,0,0,967680,967680,1935360] (zs T y) := by
  rw [s_10_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 7 = SixTests.dot ![311040,1244160,0,622080,2764800,0,0,138240,0,0,0,1658880] (zs T y) := by
  rw [s_10_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 8 = SixTests.dot ![241920,967680,0,483840,2903040,0,0,0,0,0,0,3870720] (zs T y) := by
  rw [s_10_8 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 9 = SixTests.dot ![466560,449280,0,518400,1036800,0,207360,622080,0,276480,414720,1451520] (zs T y) := by
  rw [s_10_9 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_10_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 10 10 = SixTests.dot ![80640,483840,0,483840,1935360,0,0,645120,0,645120,1290240,2903040] (zs T y) := by
  rw [s_10_10 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 0 = SixTests.dot ![8709120,0,483840,2903040,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_11_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 1 = SixTests.dot ![52254720,0,5806080,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_11_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 2 = SixTests.dot ![8709120,0,0,5806080,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_11_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 3 = SixTests.dot ![2799360,0,194400,1270080,0,77760,259200,777600,0,0,0,0] (zs T y) := by
  rw [s_11_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 4 = SixTests.dot ![2799360,0,103680,1451520,0,0,622080,1244160,0,0,0,0] (zs T y) := by
  rw [s_11_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 5 = SixTests.dot ![16796160,0,2695680,0,0,1244160,0,0,0,0,0,0] (zs T y) := by
  rw [s_11_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 6 = SixTests.dot ![8709120,0,483840,0,0,0,2903040,0,0,0,0,0] (zs T y) := by
  rw [s_11_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 7 = SixTests.dot ![2799360,0,0,2419200,0,0,276480,1244160,0,0,0,0] (zs T y) := by
  rw [s_11_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 8 = SixTests.dot ![2177280,0,0,3386880,0,0,0,2903040,0,0,0,0] (zs T y) := by
  rw [s_11_8 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 9 = SixTests.dot ![2177280,0,241920,1451520,0,207360,483840,1658880,0,0,0,0] (zs T y) := by
  rw [s_11_9 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 10 = SixTests.dot ![2177280,0,0,2419200,0,0,967680,2903040,0,0,0,0] (zs T y) := by
  rw [s_11_10 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_11_11 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 11 11 = SixTests.dot ![13063680,0,3386880,0,0,2903040,0,0,0,0,0,0] (zs T y) := by
  rw [s_11_11 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_0 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 0 = SixTests.dot ![2903040,5806080,0,0,5806080,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_12_0 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_1 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 1 = SixTests.dot ![29030400,0,0,0,0,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_12_1 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_2 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 2 = SixTests.dot ![0,9676800,0,0,19353600,0,0,0,0,0,0,0] (zs T y) := by
  rw [s_12_2 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_3 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 3 = SixTests.dot ![933120,1866240,0,0,2280960,0,138240,0,0,276480,414720,829440] (zs T y) := by
  rw [s_12_3 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_4 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 4 = SixTests.dot ![725760,1451520,0,0,2903040,0,0,0,0,483840,1451520,1451520] (zs T y) := by
  rw [s_12_4 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_5 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 5 = SixTests.dot ![10160640,0,0,0,0,0,1935360,0,0,0,0,0] (zs T y) := by
  rw [s_12_5 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_6 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 6 = SixTests.dot ![2903040,0,0,0,5806080,0,0,0,0,0,5806080,0] (zs T y) := by
  rw [s_12_6 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_7 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 7 = SixTests.dot ![0,3386880,0,0,6773760,0,0,0,0,0,0,1935360] (zs T y) := by
  rw [s_12_7 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_8 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 8 = SixTests.dot ![0,2903040,0,0,5806080,0,0,0,0,0,0,5806080] (zs T y) := by
  rw [s_12_8 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_9 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 9 = SixTests.dot ![725760,1451520,0,0,1935360,0,483840,0,0,967680,967680,1935360] (zs T y) := by
  rw [s_12_9 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_10 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 10 = SixTests.dot ![0,967680,0,0,3870720,0,0,0,0,1935360,3870720,3870720] (zs T y) := by
  rw [s_12_10 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_11 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 11 = SixTests.dot ![8709120,0,0,0,0,0,5806080,0,0,0,0,0] (zs T y) := by
  rw [s_12_11 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma ms_12_12 (T : Q6) (hu : T.Normal 1) (y : X) :
    pairS T y 12 12 = SixTests.dot ![0,0,0,0,9676800,0,0,0,0,0,19353600,0] (zs T y) := by
  rw [s_12_12 T hu y]
  simp [SixTests.dot,Fin.sum_univ_succ,zs]
  <;> ring

lemma smatline0 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 0 j = SixTests.dot (smat 0 j) (zs T y) := by
  fin_cases j
  · exact ms_0_0 T hu y
  · exact (psym T y 0 1).trans (ms_1_0 T hu y)
  · exact (psym T y 0 2).trans (ms_2_0 T hu y)
  · exact (psym T y 0 3).trans (ms_3_0 T hu y)
  · exact (psym T y 0 4).trans (ms_4_0 T hu y)
  · exact (psym T y 0 5).trans (ms_5_0 T hu y)
  · exact (psym T y 0 6).trans (ms_6_0 T hu y)
  · exact (psym T y 0 7).trans (ms_7_0 T hu y)
  · exact (psym T y 0 8).trans (ms_8_0 T hu y)
  · exact (psym T y 0 9).trans (ms_9_0 T hu y)
  · exact (psym T y 0 10).trans (ms_10_0 T hu y)
  · exact (psym T y 0 11).trans (ms_11_0 T hu y)
  · exact (psym T y 0 12).trans (ms_12_0 T hu y)

lemma smatline1 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 1 j = SixTests.dot (smat 1 j) (zs T y) := by
  fin_cases j
  · exact ms_1_0 T hu y
  · exact ms_1_1 T hu y
  · exact (psym T y 1 2).trans (ms_2_1 T hu y)
  · exact (psym T y 1 3).trans (ms_3_1 T hu y)
  · exact (psym T y 1 4).trans (ms_4_1 T hu y)
  · exact (psym T y 1 5).trans (ms_5_1 T hu y)
  · exact (psym T y 1 6).trans (ms_6_1 T hu y)
  · exact (psym T y 1 7).trans (ms_7_1 T hu y)
  · exact (psym T y 1 8).trans (ms_8_1 T hu y)
  · exact (psym T y 1 9).trans (ms_9_1 T hu y)
  · exact (psym T y 1 10).trans (ms_10_1 T hu y)
  · exact (psym T y 1 11).trans (ms_11_1 T hu y)
  · exact (psym T y 1 12).trans (ms_12_1 T hu y)

lemma smatline2 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 2 j = SixTests.dot (smat 2 j) (zs T y) := by
  fin_cases j
  · exact ms_2_0 T hu y
  · exact ms_2_1 T hu y
  · exact ms_2_2 T hu y
  · exact (psym T y 2 3).trans (ms_3_2 T hu y)
  · exact (psym T y 2 4).trans (ms_4_2 T hu y)
  · exact (psym T y 2 5).trans (ms_5_2 T hu y)
  · exact (psym T y 2 6).trans (ms_6_2 T hu y)
  · exact (psym T y 2 7).trans (ms_7_2 T hu y)
  · exact (psym T y 2 8).trans (ms_8_2 T hu y)
  · exact (psym T y 2 9).trans (ms_9_2 T hu y)
  · exact (psym T y 2 10).trans (ms_10_2 T hu y)
  · exact (psym T y 2 11).trans (ms_11_2 T hu y)
  · exact (psym T y 2 12).trans (ms_12_2 T hu y)

lemma smatline3 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 3 j = SixTests.dot (smat 3 j) (zs T y) := by
  fin_cases j
  · exact ms_3_0 T hu y
  · exact ms_3_1 T hu y
  · exact ms_3_2 T hu y
  · exact ms_3_3 T hu y
  · exact (psym T y 3 4).trans (ms_4_3 T hu y)
  · exact (psym T y 3 5).trans (ms_5_3 T hu y)
  · exact (psym T y 3 6).trans (ms_6_3 T hu y)
  · exact (psym T y 3 7).trans (ms_7_3 T hu y)
  · exact (psym T y 3 8).trans (ms_8_3 T hu y)
  · exact (psym T y 3 9).trans (ms_9_3 T hu y)
  · exact (psym T y 3 10).trans (ms_10_3 T hu y)
  · exact (psym T y 3 11).trans (ms_11_3 T hu y)
  · exact (psym T y 3 12).trans (ms_12_3 T hu y)

lemma smatline4 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 4 j = SixTests.dot (smat 4 j) (zs T y) := by
  fin_cases j
  · exact ms_4_0 T hu y
  · exact ms_4_1 T hu y
  · exact ms_4_2 T hu y
  · exact ms_4_3 T hu y
  · exact ms_4_4 T hu y
  · exact (psym T y 4 5).trans (ms_5_4 T hu y)
  · exact (psym T y 4 6).trans (ms_6_4 T hu y)
  · exact (psym T y 4 7).trans (ms_7_4 T hu y)
  · exact (psym T y 4 8).trans (ms_8_4 T hu y)
  · exact (psym T y 4 9).trans (ms_9_4 T hu y)
  · exact (psym T y 4 10).trans (ms_10_4 T hu y)
  · exact (psym T y 4 11).trans (ms_11_4 T hu y)
  · exact (psym T y 4 12).trans (ms_12_4 T hu y)

lemma smatline5 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 5 j = SixTests.dot (smat 5 j) (zs T y) := by
  fin_cases j
  · exact ms_5_0 T hu y
  · exact ms_5_1 T hu y
  · exact ms_5_2 T hu y
  · exact ms_5_3 T hu y
  · exact ms_5_4 T hu y
  · exact ms_5_5 T hu y
  · exact (psym T y 5 6).trans (ms_6_5 T hu y)
  · exact (psym T y 5 7).trans (ms_7_5 T hu y)
  · exact (psym T y 5 8).trans (ms_8_5 T hu y)
  · exact (psym T y 5 9).trans (ms_9_5 T hu y)
  · exact (psym T y 5 10).trans (ms_10_5 T hu y)
  · exact (psym T y 5 11).trans (ms_11_5 T hu y)
  · exact (psym T y 5 12).trans (ms_12_5 T hu y)

lemma smatline6 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 6 j = SixTests.dot (smat 6 j) (zs T y) := by
  fin_cases j
  · exact ms_6_0 T hu y
  · exact ms_6_1 T hu y
  · exact ms_6_2 T hu y
  · exact ms_6_3 T hu y
  · exact ms_6_4 T hu y
  · exact ms_6_5 T hu y
  · exact ms_6_6 T hu y
  · exact (psym T y 6 7).trans (ms_7_6 T hu y)
  · exact (psym T y 6 8).trans (ms_8_6 T hu y)
  · exact (psym T y 6 9).trans (ms_9_6 T hu y)
  · exact (psym T y 6 10).trans (ms_10_6 T hu y)
  · exact (psym T y 6 11).trans (ms_11_6 T hu y)
  · exact (psym T y 6 12).trans (ms_12_6 T hu y)

lemma smatline7 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 7 j = SixTests.dot (smat 7 j) (zs T y) := by
  fin_cases j
  · exact ms_7_0 T hu y
  · exact ms_7_1 T hu y
  · exact ms_7_2 T hu y
  · exact ms_7_3 T hu y
  · exact ms_7_4 T hu y
  · exact ms_7_5 T hu y
  · exact ms_7_6 T hu y
  · exact ms_7_7 T hu y
  · exact (psym T y 7 8).trans (ms_8_7 T hu y)
  · exact (psym T y 7 9).trans (ms_9_7 T hu y)
  · exact (psym T y 7 10).trans (ms_10_7 T hu y)
  · exact (psym T y 7 11).trans (ms_11_7 T hu y)
  · exact (psym T y 7 12).trans (ms_12_7 T hu y)

lemma smatline8 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 8 j = SixTests.dot (smat 8 j) (zs T y) := by
  fin_cases j
  · exact ms_8_0 T hu y
  · exact ms_8_1 T hu y
  · exact ms_8_2 T hu y
  · exact ms_8_3 T hu y
  · exact ms_8_4 T hu y
  · exact ms_8_5 T hu y
  · exact ms_8_6 T hu y
  · exact ms_8_7 T hu y
  · exact ms_8_8 T hu y
  · exact (psym T y 8 9).trans (ms_9_8 T hu y)
  · exact (psym T y 8 10).trans (ms_10_8 T hu y)
  · exact (psym T y 8 11).trans (ms_11_8 T hu y)
  · exact (psym T y 8 12).trans (ms_12_8 T hu y)

lemma smatline9 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 9 j = SixTests.dot (smat 9 j) (zs T y) := by
  fin_cases j
  · exact ms_9_0 T hu y
  · exact ms_9_1 T hu y
  · exact ms_9_2 T hu y
  · exact ms_9_3 T hu y
  · exact ms_9_4 T hu y
  · exact ms_9_5 T hu y
  · exact ms_9_6 T hu y
  · exact ms_9_7 T hu y
  · exact ms_9_8 T hu y
  · exact ms_9_9 T hu y
  · exact (psym T y 9 10).trans (ms_10_9 T hu y)
  · exact (psym T y 9 11).trans (ms_11_9 T hu y)
  · exact (psym T y 9 12).trans (ms_12_9 T hu y)

lemma smatline10 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 10 j = SixTests.dot (smat 10 j) (zs T y) := by
  fin_cases j
  · exact ms_10_0 T hu y
  · exact ms_10_1 T hu y
  · exact ms_10_2 T hu y
  · exact ms_10_3 T hu y
  · exact ms_10_4 T hu y
  · exact ms_10_5 T hu y
  · exact ms_10_6 T hu y
  · exact ms_10_7 T hu y
  · exact ms_10_8 T hu y
  · exact ms_10_9 T hu y
  · exact ms_10_10 T hu y
  · exact (psym T y 10 11).trans (ms_11_10 T hu y)
  · exact (psym T y 10 12).trans (ms_12_10 T hu y)

lemma smatline11 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 11 j = SixTests.dot (smat 11 j) (zs T y) := by
  fin_cases j
  · exact ms_11_0 T hu y
  · exact ms_11_1 T hu y
  · exact ms_11_2 T hu y
  · exact ms_11_3 T hu y
  · exact ms_11_4 T hu y
  · exact ms_11_5 T hu y
  · exact ms_11_6 T hu y
  · exact ms_11_7 T hu y
  · exact ms_11_8 T hu y
  · exact ms_11_9 T hu y
  · exact ms_11_10 T hu y
  · exact ms_11_11 T hu y
  · exact (psym T y 11 12).trans (ms_12_11 T hu y)

lemma smatline12 (T : Q6) (hu : T.Normal 1) (y : X) (j : Fin 13) :
    pairS T y 12 j = SixTests.dot (smat 12 j) (zs T y) := by
  fin_cases j
  · exact ms_12_0 T hu y
  · exact ms_12_1 T hu y
  · exact ms_12_2 T hu y
  · exact ms_12_3 T hu y
  · exact ms_12_4 T hu y
  · exact ms_12_5 T hu y
  · exact ms_12_6 T hu y
  · exact ms_12_7 T hu y
  · exact ms_12_8 T hu y
  · exact ms_12_9 T hu y
  · exact ms_12_10 T hu y
  · exact ms_12_11 T hu y
  · exact ms_12_12 T hu y

theorem smat_entry (T : Q6) (hu : T.Normal 1) (y : X) (i j : Fin 13) :
    pairS T y i j = SixTests.dot (smat i j) (zs T y) := by
  fin_cases i
  · exact smatline0 T hu y j
  · exact smatline1 T hu y j
  · exact smatline2 T hu y j
  · exact smatline3 T hu y j
  · exact smatline4 T hu y j
  · exact smatline5 T hu y j
  · exact smatline6 T hu y j
  · exact smatline7 T hu y j
  · exact smatline8 T hu y j
  · exact smatline9 T hu y j
  · exact smatline10 T hu y j
  · exact smatline11 T hu y j
  · exact smatline12 T hu y j

end

end S6
