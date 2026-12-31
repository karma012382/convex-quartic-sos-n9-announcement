import ConvexQuarticSix.Entry

/-! Weighted contraction of the integer rows with the rational matrices. -/

namespace S6

open SixTests SOSSeparation Finset SphereMoment

noncomputable section

set_option maxHeartbeats 12000000

set_option maxRecDepth 26000

set_option linter.unnecessarySeqFocus false

set_option linter.unusedTactic false

set_option linter.unusedVariables false

set_option linter.unusedSimpArgs false

lemma contract0 : ∀ j, contract smat (vector 0) j = row 0 j := by decide +kernel

lemma contract1 : ∀ j, contract smat (vector 1) j = row 1 j := by decide +kernel

lemma contract2 : ∀ j, contract smat (vector 2) j = row 2 j := by decide +kernel

lemma contract3 : ∀ j, contract smat (vector 3) j = row 3 j := by decide +kernel

lemma contract4 : ∀ j, contract smat (vector 4) j = row 4 j := by decide +kernel

lemma contract5 : ∀ j, contract smat (vector 5) j = row 5 j := by decide +kernel

lemma contract6 : ∀ j, contract smat (vector 6) j = row 6 j := by decide +kernel

lemma contract7 : ∀ j, contract smat (vector 7) j = row 7 j := by decide +kernel

lemma contract8 : ∀ j, contract umat (Uv 8) j = row 8 j := by decide +kernel

lemma contract9 : ∀ j, contract vmat (Vv 9) j = row 9 j := by decide +kernel

lemma contract10 : ∀ j, contract smat (vector 10) j = row 10 j := by decide +kernel

lemma contracted (r : Fin 11) (h : r ≠ 8) (k : r ≠ 9) : contract smat (vector r) = row r := by
  funext j; fin_cases r
  · exact contract0 j
  · exact contract1 j
  · exact contract2 j
  · exact contract3 j
  · exact contract4 j
  · exact contract5 j
  · exact contract6 j
  · exact contract7 j
  · exact (h rfl).elim
  · exact (k rfl).elim
  · exact contract10 j

end

end S6
