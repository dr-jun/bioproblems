import Mathlib

namespace BioProblems.Statements.AdaptiveTrialCompleteness

/- PMC5395089 · Eqs. (1)–(6), HT and Rao–Blackwell sections, Discussion on completeness of Sₙ · https://pmc.ncbi.nlm.nih.gov/articles/PMC5395089/ -/
noncomputable def weight (n k : ℕ) (p : ℝ) := p^k*(1-p)^(n-k)
noncomputable def kernel (n k : ℕ) (c : ℕ → ℝ) := (n.choose k : ℝ)/c k
theorem nonvacuous : weight 2 1 (1/2)=1/4 ∧ kernel 2 1 (fun _ => 1/2)=4 ∧
    ((7/4:ℝ)/4+(7/6)/2)=49/48 := by norm_num [weight,kernel]

end BioProblems.Statements.AdaptiveTrialCompleteness
