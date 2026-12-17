import SmoothedSDP.PaperTheorem

/-!
Run with `lake env lean Check.lean` after building SmoothedSDP.PaperTheorem.
The first declaration expands both feasibility questions, the mean and the tail.
-/

#check SmoothedSDP.theorem1_paper_with_tail
#print axioms SmoothedSDP.theorem1_paper_with_tail

#check SmoothedSDP.theorem1_paper
#print axioms SmoothedSDP.theorem1_paper

#check SmoothedSDP.theorem1_verified
#print axioms SmoothedSDP.theorem1_verified
