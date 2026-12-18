import Mathlib

namespace BioProblems.Statements.GataFiveEquilibria

noncomputable section

/-! Tian & Smith-Miles, PMC4080254, Eq. (1), "Steady states of the mathematical model".
The third coordinate is z (PU.1), as in the prose and Eq. (9), despite dc/dt in (1).
Take k₂* = 0, a₁ = 4, c₁ = 5, c₃ = 2, a₂ = 8, b₁ = 6 and every other coefficient one.
These are constructed positive parameters, not a fit or a claim about stability. -/

def stationary (x y z : ℝ) : Prop :=
  (4*x + 8*y) / (1+x+y+z+x*z) - x = 0 ∧
  6*y / (1+x+y+z+y*z) - y = 0 ∧
  5*z / (1+2*x+y+z+x*z+y*z) - z = 0

def points : Finset (ℝ × ℝ × ℝ) :=
  {(0,0,0), (3,0,0), (0,0,4), (1,0,1), (4,1,0)}

def TargetClassification : Prop :=
  points.card = 5 ∧
  ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
    (stationary x y z ↔ (x,y,z) ∈ points)

theorem nonvacuous : stationary 1 0 1 ∧ stationary 4 1 0 := by
  norm_num [stationary]

/- A second specialization enforces a₇=3a₄=b₆, c₇=c₆ and (6)–(8).
k₁=4, k₂=k₃=1, a=(44,3,1,1,3,6,3), b=(6,1,1,1,1,3),
c=(11,1,6,1,1,3,3). The nonzero axial levels are both 10. -/
def balanced (x y z : ℝ) : Prop :=
  (44*x+3*y)/(1+x+3*y+6*z+3*x*z) - 4*x = 0 ∧
  6*y/(1+x+y+z+3*y*z) - y = 0 ∧
  11*z/(1+6*x+y+z+3*x*z+3*y*z) - z = 0

def boundaryPts : Finset (ℝ × ℝ × ℝ) :=
  {(0,0,0), (10,0,0), (0,0,10), (1,0,1), (1,4,0), (15/8,25/8,0)}

def TargetSeven : Prop :=
  ∃ S : Finset (ℝ × ℝ × ℝ), S.card = 7 ∧
    ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ balanced p.1 p.2.1 p.2.2

end

end BioProblems.Statements.GataFiveEquilibria
