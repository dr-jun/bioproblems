import BioProblems.Statements.MutationSplitDispersion
open BioProblems.Statements.MutationSplitDispersion

namespace BioProblems.Proofs.MutationSplitDispersion

/- PMC13058938 · SPG process, Eqs. 3–8 and derivation after Eq. 11 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13058938/ -/
theorem solution_counter : ¬ moments 2 8 (2^2/8) (2/8) := by norm_num [moments]

theorem solution_scale (m v a t : ℝ) (hm : 0 < m) (hv : 0 < v) :
    moments m v a t ↔ a=m^2/v ∧ t=v/m := by
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor
    · apply (eq_div_iff hv.ne').mpr
      ring
    · apply (eq_div_iff hm.ne').mpr
      ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp

theorem solution_overlap (p q r m v : ℝ) :
    m*(p+q+2*r)+v*(p+q)^2 - (m*p+v*p^2) - (m*q+v*q^2) =
      2*(m*r+v*p*q) := by ring

theorem solution_heterogeneous (a b u v : ℝ) :
    (a*u+b*v)*(a*u^3+b*v^3)-(a*u^2+b*v^2)^2=a*b*u*v*(u-v)^2 := by ring

end BioProblems.Proofs.MutationSplitDispersion
