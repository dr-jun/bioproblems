import BioProblems.Statements.RelapseSignalLaw
open BioProblems.Statements.RelapseSignalLaw

namespace BioProblems.Proofs.RelapseSignalLaw

/- Fig. 1A–B, Eqs. (1)–(5), MRD–TTR Hill function and validation
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8447492.1/PMC8447492.1.xml -/

theorem solution_family (a z t : ℝ) :
    childLaw a z t-t=(t-1)*(z*t-(1-2*a+z)) := by unfold childLaw; ring

theorem solution_sibling_witness :
    childLaw (1/2) 0 0=0 ∧ childLaw (1/2) (1/2) 0=1/2 ∧
    childLaw (1/2) 0 2=2 ∧ childLaw (1/2) (1/2) 2=5/2 := by norm_num [childLaw]

theorem solution_marginal (a z : ℝ) :
    (1-2*a+z)+2*(a-z)+z=1 ∧ 2*(a-z)+2*z=2*a := by constructor <;> ring

theorem solution_crowding (m h : ℝ) (a : 0 ≤ m) :
    0 ≤ m*max 0 h := mul_nonneg a (le_max_left _ _)

end BioProblems.Proofs.RelapseSignalLaw
