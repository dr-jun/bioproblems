import Mathlib

namespace BioProblems.Statements.PermutedSurvivalTails

/- PMC4423942 · Eq. (1), Exact and approximate log-rank distribution, TCGA cancer data, Fig. S6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4423942/ -/
noncomputable def hit (x z : ℝ) : ℝ := if |z| ≤ |x| then 1 else 0
noncomputable def left (x z : ℝ) : ℝ := if x ≤ -|z| then 1 else 0
noncomputable def right (x z : ℝ) : ℝ := if |z| ≤ x then 1 else 0
noncomputable def atom (x z : ℝ) : ℝ := if x = 0 ∧ z = 0 then 1 else 0
noncomputable def step (n m t r c v x : ℝ) := v+c*(x-(m-r)/(n-t))

theorem nonvacuous :
    step 3 1 0 0 0 0 1 = 0 ∧ step 3 1 1 0 1 0 1 = 1/2 ∧
    step 3 1 1 0 1 0 0 = -(1/2) := by norm_num [step]

end BioProblems.Statements.PermutedSurvivalTails
