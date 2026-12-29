import OMAReductions.R_oeis_a158361_R1_H1_R1_H2_R1_H1_R1

/-!
The parent requires a singleton family. Its cardinality cannot exceed two.
-/

theorem OMA.solution : OMA.R_oeis_a158361_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro fs large one
  omega
