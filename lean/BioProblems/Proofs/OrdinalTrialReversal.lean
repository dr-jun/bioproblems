import BioProblems.Statements.OrdinalTrialReversal
open BioProblems.Statements.OrdinalTrialReversal

namespace BioProblems.Proofs.OrdinalTrialReversal

/- arXiv:1611.06851v1 · IRT ratios, eta decomposition, reversibility and Table 1 · https://arxiv.org/abs/1611.06851v1 -/
theorem solution_reflect (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1-a/(a+b) = b/(b+a) := by field_simp; ring
theorem solution_sequential (x : ℝ) (hx : 0 < x) :
    1/(1+x)+x/(1+x)^2+lastProb x = 1 ∧ reverseOdds x = x^2/(1+2*x) := by
  have h : 0 < 1-lastProb x := by
    unfold lastProb; rw [sub_pos,div_lt_one (by positivity)]; nlinarith
  constructor
  · unfold lastProb; field_simp; ring
  · unfold reverseOdds
    rw [div_eq_div_iff h.ne' (by positivity)]
    unfold lastProb; field_simp; ring
theorem solution_no_reverse :
    ¬ ∃ c : ℝ, ∀ x : ℝ, 0 < x → reverseOdds x = c*x := by
  rintro ⟨c,h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  norm_num [reverseOdds,lastProb] at h1 h2
  linarith
theorem solution_shift (x y c : ℝ) : (x+c)-(y+c) = x-y := by ring

end BioProblems.Proofs.OrdinalTrialReversal
