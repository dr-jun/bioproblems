import BioProblems.Statements.IronPortalBalance
open BioProblems.Statements.IronPortalBalance

namespace BioProblems.Proofs.IronPortalBalance

/- PBPK model development (1)–(9), Tables 1–2, healthy and deficient states
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11870943.1/PMC11870943.1.xml -/

theorem solution_iron_balance (g s l b o G S L B O j k loss : ℝ) :
    (g-G)+(b-B-j)+(j-k)+(s+k-S)+(l+G+S-L)+(L+B+O-g-s-l-b-o-loss)+(o-O)
    = -loss := by ring

theorem solution_double_count (g s : ℝ) (hg : 0 < g) (hs : 0 < s) :
    0 < g+s := by positivity

theorem solution_auc (dose loss area delta : ℝ) (hl : 0 < loss)
    (h : delta = dose-loss*area) : area=(dose-delta)/loss := by
  rw [eq_div_iff hl.ne']
  nlinarith

end BioProblems.Proofs.IronPortalBalance
