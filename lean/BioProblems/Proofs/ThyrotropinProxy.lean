import BioProblems.Statements.ThyrotropinProxy
open BioProblems.Statements.ThyrotropinProxy

namespace BioProblems.Proofs.ThyrotropinProxy

/- PMC5818467 · Results and Discussion, optimized rhTSH formula and regression · https://pmc.ncbi.nlm.nih.gov/articles/PMC5818467/ -/
theorem solution_inverse (z d : ℝ) :
    response (fitted z) d 1=100 ↔ d=inverseFit z := by
  have h : 0 < fitted z := Real.exp_pos _
  rw [inverseFit,eq_div_iff h.ne']
  unfold response
  rw [pow_one]
  constructor <;> intro hh <;> linarith

theorem solution_monotone : StrictMono inverseFit := by
  intro x y h
  unfold inverseFit fitted
  apply div_lt_div_of_pos_left (by norm_num) (Real.exp_pos _)
  exact Real.exp_lt_exp.mpr (by linarith)

theorem solution_factor (z h : ℝ) :
    inverseFit (z+h) = inverseFit z * Real.exp (7/10000*h) := by
  unfold inverseFit fitted
  rw [show (58:ℝ)/10-7/10000*(z+h)=(58/10-7/10000*z)-7/10000*h by ring,Real.exp_sub]
  field_simp

theorem solution_same_data (m : ℝ) (n : ℕ) : response m (18/10) n = m := by
  norm_num [response]

theorem solution_nonidentification (z : ℝ) :
    response (fitted z) (inverseFit z) 2=100 ↔ fitted z = 100 := by
  have h : 0 < fitted z := Real.exp_pos _
  unfold response inverseFit
  field_simp
  constructor <;> intro hh <;> linarith

theorem solution_individual (z r : ℝ) :
    response (fitted z * Real.exp r) (inverseFit z) 1 = 100 * Real.exp r := by
  have h : 0 < fitted z := Real.exp_pos _
  unfold response inverseFit
  field_simp
  norm_num

end BioProblems.Proofs.ThyrotropinProxy
