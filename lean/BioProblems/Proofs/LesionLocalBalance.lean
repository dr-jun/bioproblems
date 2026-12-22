import BioProblems.Statements.LesionLocalBalance
open BioProblems.Statements.LesionLocalBalance

namespace BioProblems.Proofs.LesionLocalBalance

/- PMC10824812 · Numerical simulations, Eq. (73), Fig. 1 and FLASH discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC10824812/ -/
theorem solution_competition (n : ℝ) (hn : 0 ≤ n) :
    convertRate n / repair n = n/(40*(n+2)) ∧ n/(40*(n+2)) < 1/40 := by
  unfold repair convertRate
  constructor
  · field_simp
    ring
  · rw [div_lt_iff₀ (by positivity)]
    linarith

theorem solution_cluster (n m : ℝ) (hn : 0 < n) (hm : 0 < m) :
    ∃ d : ℝ, 0 < d ∧
      n*repair n+m*repair m-(n+m)*repair (n+m) = 4*d ∧
      (n+m)*convertRate (n+m)-n*convertRate n-m*convertRate m = d/10 ∧
      pairs (n+m)-pairs n-pairs m = n*m := by
  refine ⟨n*m*(n+m+2)/((n+1)*(m+1)*(n+m+1)), by positivity, ?_, ?_, ?_⟩
  · unfold repair
    field_simp
    ring
  · unfold convertRate
    field_simp
    ring
  · unfold pairs
    ring

end BioProblems.Proofs.LesionLocalBalance
