import Mathlib

/- Eqs. (1)–(6), Table 1, P1/P2 and Fig. 10
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5998901.1/PMC5998901.1.xml -/
namespace BioProblems.Statements.MarrowFeedbackCompetition
noncomputable section

def growth (p z : ℝ) := p*(2-z)-1
def prog (d D p v : ℝ) := d*D/(2*(1-p)*v)

theorem nonvacuous : prog 1 (1/2) (1/2) (1/2)=1 ∧ growth (2/3) (1/2)=0 := by
  norm_num [prog,growth]

end
end BioProblems.Statements.MarrowFeedbackCompetition
