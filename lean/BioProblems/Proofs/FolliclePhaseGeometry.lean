import BioProblems.Statements.FolliclePhaseGeometry
open BioProblems.Statements.FolliclePhaseGeometry

namespace BioProblems.Proofs.FolliclePhaseGeometry

/- PMC12118625, Eqs 1–6 and binary phase score in Materials and Methods · https://doi.org/10.1126/sciadv.adt2771 -/
theorem solution_bisector (x y a b c d : ℝ) :
    0 < Real.sqrt (sqdist x y a b)-Real.sqrt (sqdist x y c d) ↔
    0 < 2*x*(c-a)+2*y*(d-b)+a^2+b^2-c^2-d^2 := by
  rw [sub_pos, Real.sqrt_lt_sqrt_iff (by unfold sqdist;positivity : 0 ≤ sqdist x y c d)]
  unfold sqdist
  constructor <;> intro h <;> linarith
theorem solution_normalization :
    sqdist (2/5) (2/5) 1 1 > sqdist (2/5) (2/5) 0 0 ∧
    sqdist (4/5) (4/5) 1 1 < sqdist (4/5) (4/5) 0 0 := by norm_num [sqdist]
theorem solution_drift (y b v u t : ℝ) :
    (y+u+v*t)-(b+v)*(t-1) = y-b*(t-1)+(u+v) := by ring
theorem solution_modulus (x : ℝ) (h : 3/10≤x) (u : x≤1/2) :
    1≤(1-x^2)/(1-(1/2:ℝ)^2) ∧ (1-x^2)/(1-(1/2:ℝ)^2)≤91/75 := by
  norm_num
  constructor <;> nlinarith

end BioProblems.Proofs.FolliclePhaseGeometry
