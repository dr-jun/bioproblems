import Mathlib

namespace BioProblems.Statements.ColorectalRbpContrast

/- PMC8029696 · Risk score equation, Table 1, Fig. 5 and validation cohort · https://pmc.ncbi.nlm.nih.gov/articles/PMC8029696/ -/
noncomputable def risk (a b c d e f g h i : ℝ) :=
  (2943*a + 4835*b + 3609*c - 1757*d - 3660*e - 4157*f +
    5460*g + 4375*h + 1639*i)/10000
theorem nonvacuous : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ risk a 0 0 b 0 0 0 0 0 = 0 :=
  ⟨1757,2943, by norm_num [risk]⟩

end BioProblems.Statements.ColorectalRbpContrast
