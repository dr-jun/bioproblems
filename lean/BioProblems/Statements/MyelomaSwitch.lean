import Mathlib

/- TrackBNine · Eqs. 4–8, Table 1 and Figs. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12364355.1/PMC12364355.1.xml -/
namespace BioProblems.Statements.MyelomaSwitch
noncomputable section

def actionCost (q u : ℝ) := u^2-q*u
def switch (a p mu m d lA lP lN : ℝ) := mu*a*lA + m*p*lP + d*p*(lP-lN)

theorem nonvacuous : switch 1 1 1 1 2 0 1 2 = -1 ∧
    switch 1 1 1 1 0 0 1 2 = 1 := by norm_num [switch]

end
end BioProblems.Statements.MyelomaSwitch
