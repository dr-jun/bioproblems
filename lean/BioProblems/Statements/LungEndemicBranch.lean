import Mathlib

/- Equations (2)–(3), D1, printed starred state, R0, Theorems 3.1–3.3 and 5.1.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10939278.1/PMC10939278.1.xml -/
namespace BioProblems.Statements.LungEndemicBranch
noncomputable section

-- α=2, β=1/2, γ=φ=ρ=κ=1, λ=ω=1/2, a=d=1
def equilibrium (μ T C D I Z : ℝ) :=
  T*(1-T-C)=0 ∧ C*(T+D-1)=0 ∧ μ=(C+1)*D ∧ D/2=I ∧ I=Z
theorem nonvacuous : equilibrium (21/16) (1/4) (3/4) (3/4) (3/8) (3/8) := by
  norm_num [equilibrium]

end
end BioProblems.Statements.LungEndemicBranch
