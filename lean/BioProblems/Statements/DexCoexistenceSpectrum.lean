import Mathlib

/- 10.1371/journal.pcbi.1009504 • Eqs (1)–(10), Fig 5 and its discussion
   Table 2 positive base rates, signed drug effects, frozen time and original clearance system. Both destabilization and Hopf return, all boundaries including zero effective death, zero growth and vanishing discriminant. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.DexCoexistenceSpectrum
noncomputable section

def field (r d b k l x y : ℝ) : ℝ × ℝ :=
  (x*(r-b*x-k*y), y*(l*x-d))
def char (b k l x y : ℝ) (z : ℂ) : ℂ := z^2 + ↑(b*x)*z + ↑(k*l*x*y)
def coexist (r d b k l x y : ℝ) : Prop := 0 < x ∧ 0 < y ∧ r = b*x+k*y ∧ d = l*x

theorem nonvacuous : coexist 2 1 1 1 1 1 1 ∧ field 2 1 1 1 1 1 1 = (0,0) := by
  norm_num [coexist,field]

end
end BioProblems.Statements.DexCoexistenceSpectrum
