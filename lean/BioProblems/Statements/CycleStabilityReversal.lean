import Mathlib

/- Deterministic Models, eqs:systemLV, ctr:lvPhase2, ctr:lvPhase3, eq:inclinacaoLvBio, eq:systemRep, Cycle stability conjecture and Moran process discussion.
   https://arxiv.org/src/2409.06867 -/
namespace BioProblems.Statements.CycleStabilityReversal
noncomputable section

def det (a b c d : ℝ) := a*d-b*c
def phaseOK (r s : ℝ) : Prop :=
  0 < r ∧ 0 < s ∧ r / 6 < 13/7 ∧ r / 4 < 3 ∧ s / 5 < 3 ∧ s / (13/3) < 13/7
theorem nonvacuous : phaseOK (19/2) (22/3) ∧
    (7:ℝ)/4 < 13/7 ∧ (7:ℝ)/4 < 13/3 ∧ (1:ℝ)<2/(1/2) := by
  norm_num [phaseOK]

end
end BioProblems.Statements.CycleStabilityReversal
