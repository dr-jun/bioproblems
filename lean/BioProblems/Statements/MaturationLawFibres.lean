import Mathlib

/- 10.1080/15326340802232244 • Theorem labelled th:law, eq:moy, subsection ss:identif
   Injectivity of full conditional count law at deterministic initial count, time-varying intensities, possible zero rates, delay and compensating transformations including unit input. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.MaturationLawFibres
noncomputable section

def arrivals (rate loss : ℝ) : ℝ := rate * Real.exp (-loss)
def moments (m p b : ℝ) : ℝ × ℝ := (m*p+b,m*p*(1-p)+b)

theorem nonvacuous : ∃ r s g h : ℝ, 0 < r ∧ 0 < s ∧ 0 ≤ g ∧ 0 ≤ h ∧ r ≠ s ∧
    arrivals r g = arrivals s h := by
  refine ⟨1,Real.exp 1,0,1,by norm_num,Real.exp_pos _,le_rfl,by norm_num,?_,?_⟩
  · exact ne_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))
  · unfold arrivals
    simp [← Real.exp_add]

end
end BioProblems.Statements.MaturationLawFibres
