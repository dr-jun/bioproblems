import BioProblems.Statements.LumenScale

namespace BioProblems.Proofs.LumenScale
open BioProblems.Statements.LumenScale

theorem solution_printed (p v a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    printSq p (v*k^3) (a*k^2) = printSq p v a/k^3 := by
  unfold printSq
  field_simp

theorem solution_invariance (p v a k : ℝ) (ha : 0 < a) (hk : 0 < k) :
    scaleFree p (v*k^3) (a*k^2)=scaleFree p v a := by
  unfold scaleFree
  field_simp

theorem solution_sphere (p r : ℝ) (hp : 0 < p) (hr : 0 < r) :
    scaleFree p (4*p*r^3/3) (4*p*r^2)=1 := by
  unfold scaleFree
  field_simp
  ring

theorem solution_intercept (x : ℝ) :
    2*(0.68*x-0.0055)=1.36*x-0.011 ∧ 2*(0.68*x-0.0055) ≠ 1.36*x-0.11 := by
  constructor <;> linarith

theorem solution_nominal :
    ((1.36:ℝ)*0.30-0.011)/(1.36*0.14-0.011) < 2.3 ∧
    3.7 < ((1.36:ℝ)*0.30-0.11)/(1.36*0.14-0.11) := by norm_num

theorem solution_interval (x y : ℝ) (hx : x ≤ 0.32) (hy : 0.12 ≤ y) :
    (1.36*x-0.011)/(1.36*y-0.011)<3.4 := by
  have h : 0 < 1.36*y-0.011 := by linarith
  rw [div_lt_iff₀ h]
  linarith

theorem solution_pressure_ratio (x y a b : ℝ) (hy : 0 < y) (hb : 0 < b)
    (h : b < a*y) (hxy : y < x) : x/y < (a*x-b)/(a*y-b) := by
  rw [div_lt_div_iff₀ hy (sub_pos.mpr h)]
  nlinarith

end BioProblems.Proofs.LumenScale
