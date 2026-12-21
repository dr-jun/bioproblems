import Mathlib

namespace BioProblems.Statements.InfusionRecourse

/- Two-stage SMIP, timeeq to Isign, Proposition 1 and Appendix · https://arxiv.org/abs/2001.06806 -/
def charge (wait overtime idle : ℚ) := (wait + 8*overtime + idle)/10

def legal (x y : ℚ) (share : Prop) : Prop :=
  0 ≤ x ∧ 1 ≤ y ∧ x ≤ y ∧ (share → x+2 ≤ y) ∧ x+16 ≤ 20 ∧ y+15 ≤ 20

theorem nonvacuous : legal 0 1 False := by norm_num [legal]

end BioProblems.Statements.InfusionRecourse
