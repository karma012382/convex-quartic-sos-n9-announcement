import ConvexQuarticSix

/-!
Run with `lake env lean CheckAxioms.lean`.  Prints the main statements and the axioms they use.
-/

#check @S6.convex_quartic_sos
#check @ConvexQuartic.convex_quartic_sos
#check @ConvexQuartic.convex_quartic_isSumSq
#check @ConvexQuartic.convex_quartic_sub_sq_sos
#check @QuarticNormalization.general_convex_quartic_sos_of_normalized
#check @S6.isSumSq_iff
#check @S6.hypotheses_satisfiable
#check @S6.convexity_needed
#check @S6.homogeneity_needed
#check @S6.converse_fails

#print axioms S6.convex_quartic_sos
#print axioms ConvexQuartic.convex_quartic_sos
#print axioms ConvexQuartic.convex_quartic_isSumSq
#print axioms ConvexQuartic.convex_quartic_sub_sq_sos
#print axioms QuarticNormalization.general_convex_quartic_sos_of_normalized
#print axioms S6.isSumSq_iff
#print axioms S6.hypotheses_satisfiable
#print axioms S6.convexity_needed
#print axioms S6.homogeneity_needed
#print axioms S6.converse_fails
