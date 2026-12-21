import BioProblems.Statements.TherapyInverseLikelihood
open BioProblems.Statements.TherapyInverseLikelihood

namespace BioProblems.Proofs.TherapyInverseLikelihood

/- Eqs. (3)–(7), (13)–(19), Analysis 1, Table 2 and Fig. 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12330887.1/PMC12330887.1.xml -/

theorem solution_printed (σ a b : ℝ) (hs : 0 < σ) (h : a < b) :
    weight σ a < weight σ b ∧ errorCost σ b < errorCost σ a := by
  have h1 := div_lt_div_of_pos_right h (show 0 < 2*σ^2 by positivity)
  exact ⟨Real.exp_lt_exp.mpr h1, Real.exp_lt_exp.mpr (neg_lt_neg h1)⟩

theorem solution_counterexample : 1 < weight (1/10) 1 ∧ errorCost (1/10) 1 < 1 := by
  norm_num [weight, errorCost, Real.one_lt_exp_iff, Real.exp_lt_one_iff]

theorem solution_noise (a b estimate radius : ℝ) (h : 2*radius < b-a) :
    radius < |estimate-a| ∨ radius < |estimate-b| := by
  by_contra! hn
  rcases abs_le.mp hn.1 with ⟨_, h1⟩
  rcases abs_le.mp hn.2 with ⟨h2,_⟩
  linarith

theorem solution_flat_image (D E k x α C : ℝ) :
    D*0+k*x*(1-x)-α*x*C = E*0+k*x*(1-x)-α*x*C := by ring

end BioProblems.Proofs.TherapyInverseLikelihood
