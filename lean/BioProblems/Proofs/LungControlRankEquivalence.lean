import BioProblems.Statements.LungControlRankEquivalence
open BioProblems.Statements.LungControlRankEquivalence

namespace BioProblems.Proofs.LungControlRankEquivalence

/- PMC11788688 · Tables 1, 3–5, Fig. 2 and discrimination analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11788688/ -/
theorem solution_invariant (x y : ℝ) :
    score (g x) (g y) = score (s x) (s y) := by
  have ha : g x > g y ↔ s x > s y := by unfold g s; constructor <;> intro h <;> linarith
  have hb : g x = g y ↔ s x = s y := by unfold g s; constructor <;> intro h <;> linarith
  simp only [score,ha,hb]
theorem solution_discrimination (pairs : Finset (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) :
    (∑ p ∈ pairs, w p * score (g p.1) (g p.2)) =
    ∑ p ∈ pairs, w p * score (s p.1) (s p.2) := by
  simp only [solution_invariant]
theorem solution_crossover (x : ℝ) :
    (g x=s x ↔ x=47027/333) ∧ (g x<s x ↔ x<47027/333) := by
  unfold g s
  constructor <;> constructor <;> intro h <;> linarith
theorem solution_size (x y l r : ℝ) :
    o x l > o y r ↔ x-y>10*(l-r) := by
  unfold o
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.LungControlRankEquivalence
