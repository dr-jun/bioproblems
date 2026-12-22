import BioProblems.Statements.OxaliplatinTail
open BioProblems.Statements.OxaliplatinTail

namespace BioProblems.Proofs.OxaliplatinTail

/- PMC11968489 · Pharmacokinetic analysis (C24h/kel and ln2/kel), Table 1, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11968489/ -/
theorem solution_integral (c k : ℝ) (hk : 0 < k) :
    (∫ x : ℝ in Set.Ioi 0, c*Real.exp (-k*x)) = c/k := by
  rw [MeasureTheory.integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hk)]
  simp [div_eq_mul_inv]

theorem solution_audit :
    (1:ℝ)/1 ≠ total 1 1 1 ∧ total 1 1 1=2 := by norm_num [total]

theorem solution_omission (a c k : ℝ) :
    total a c k = c/k ↔ a=0 := by simp [total]

theorem solution_clearance (a c k d : ℝ) (ha : 0 < a) (hc : 0 < c) (hk : 0 < k)
    (hd : 0 < d) : d/total a c k < d/(c/k) ∧ d/total a c k/k=d/(a*k+c) := by
  unfold total
  constructor
  · exact div_lt_div_of_pos_left hd (by positivity) (by linarith)

  · rw [div_eq_iff hk.ne',div_eq_iff (by positivity : a+c/k≠0)]
    field_simp

theorem solution_half (k : ℝ) (hk : 0 < k) :
    Real.exp (-k*(Real.log 2/k))=1/2 := by
  rw [show -k*(Real.log 2/k) = -Real.log 2 by field_simp,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<2)]
  norm_num

theorem solution_interaction :
    ((3813:ℝ)-3463)-(5179-5320)=491 ∧ ((12293:ℝ)-7242)-(13107-11969)=3913 ∧
    ((4293:ℝ)-2826)-(5443-4857)=881 ∧ ((9013:ℝ)-5086)-(12986-10188)=1129 := by norm_num

end BioProblems.Proofs.OxaliplatinTail
