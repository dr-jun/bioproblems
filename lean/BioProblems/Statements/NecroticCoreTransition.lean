import Mathlib

/- Eqs. (1.1)–(1.5), (2.31), (3.1), A1–A3, thm-1 through thm-3
   https://arxiv.org/src/2008.08770 -/
namespace BioProblems.Statements.NecroticCoreTransition
noncomputable section

def meanRate (a n w : ℝ) := a-n*w^3/3
def testRoot (f : ℝ → ℝ) (s : ℝ) : Prop :=
  0 < s ∧ f s = 0 ∧ StrictAntiOn f (Set.Ioi 0)

theorem nonvacuous : testRoot (fun x => 1-x) 1 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro x _ y _ h
  linarith

end
end BioProblems.Statements.NecroticCoreTransition
