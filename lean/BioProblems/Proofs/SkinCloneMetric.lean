import BioProblems.Statements.SkinCloneMetric
open BioProblems.Statements.SkinCloneMetric

namespace BioProblems.Proofs.SkinCloneMetric

/- PMC6115443 · Eqs. (1)–(5), Fig. 2 and mutational frequency analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6115443/ -/
theorem solution_l1 (a b : ℝ) : 2*min a b = a+b-|a-b| ∧ 2*max a b = a+b+|a-b| := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> ring

theorem solution_normalization (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) :
    (1-discrepancy a b)/(1+discrepancy a b) = a/b := by
  unfold discrepancy
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  have hh : 1+(b-a)/(a+b) = 2*b/(a+b) := by field_simp; ring
  rw [neg_sub, hh]
  field_simp
  ring

theorem solution_identifiability :
    (1/4 : ℝ)+1/4 = 1/2 ∧ (1/2 : ℝ)+0 = 1/2 ∧ (1/4 : ℝ) ≠ 1/2 := by norm_num

theorem solution_cutoff (u h f z : ℝ) :
    tailCount u f h - tailCount u z h = u*(1/f-1/z) := by
  unfold tailCount
  ring

end BioProblems.Proofs.SkinCloneMetric
