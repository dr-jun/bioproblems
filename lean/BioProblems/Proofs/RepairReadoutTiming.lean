import BioProblems.Statements.RepairReadoutTiming
open BioProblems.Statements.RepairReadoutTiming

namespace BioProblems.Proofs.RepairReadoutTiming

/- PMC10036098 · Clonogenic assay, Table 1, Figs. 4–5, reported 12 h regression equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10036098/ -/
theorem solution_initial (D : ℝ) (h : 0 < D) (u : D < 23/89) :
    0 < logSurv (-23/1000) (89/1000) D := by
  unfold logSurv
  nlinarith [mul_pos h (sub_pos.mpr u)]
theorem solution_foci (x : ℝ) :
    (-89*x+80)/100 = (-23*x+24)/100 ↔ x=28/33 := by
  constructor <;> intro h <;> linarith
theorem solution_intensity (x : ℝ) :
    (-169*x+175)/100 = (-55*x+59)/100 ↔ x=58/57 := by
  constructor <;> intro h <;> linarith
theorem solution_no_common_predictor (f : ℝ → ℝ) (x p q : ℝ)
    (h : p ≠ q) : ¬ (f x=p ∧ f x=q) := fun H => h (H.1.symm.trans H.2)
theorem solution_repair (s k l t : ℝ) (hs : 0 < s) (hk : k < l) (ht : 0 < t) :
    s*Real.exp (-l*t) < s*Real.exp (-k*t) := by
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hs
theorem solution_slope : |(-89:ℝ)/100| > |(-23:ℝ)/100| ∧
    |(-169:ℝ)/100| > |(-55:ℝ)/100| ∧
    (-89:ℝ)/100 < -23/100 ∧ (-169:ℝ)/100 < -55/100 := by norm_num

end BioProblems.Proofs.RepairReadoutTiming
