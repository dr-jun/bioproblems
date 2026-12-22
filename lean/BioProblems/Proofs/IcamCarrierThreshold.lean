import BioProblems.Statements.IcamCarrierThreshold

noncomputable section
namespace BioProblems.Proofs.IcamCarrierThreshold
open BioProblems.Statements.IcamCarrierThreshold

theorem solution_wall_error : printed 1 1 2 1 = 3/4 ∧ wall 1 1 2 1 = 3/2 := by
  norm_num [printed,wall]
theorem solution_wall (μ q h w : ℝ) (hh : 0 < h) (hw : 0 < w) :
    h * printed μ q h w = wall μ q h w ∧
    HasDerivAt (fun y : ℝ => 6*μ*q*y*(h-y)/(w*h^3)) (wall μ q h w) 0 := by
  constructor
  · unfold printed wall
    field_simp
  · have hv := (((hasDerivAt_id' (0:ℝ)).const_mul (6*μ*q)).mul
        ((hasDerivAt_id' (0:ℝ)).const_sub h)).div_const (w*h^3)
    convert! hv using 1
    unfold wall
    field_simp
    ring
theorem solution_holding {a c j : ℝ} (ha : 0 < a) (hc : 0 < c) (hj : 0 < j)
    (d ρ f τ : ℝ) :
    (10*a^2*Real.pi*τ + 2*(12*a^3*Real.pi*τ)/(a*j) ≤ 2*a*Real.pi*d*ρ/c*f) ↔
    τ ≤ limitStress a d ρ f c j := by
  unfold limitStress
  field_simp
  constructor <;> intro h <;> nlinarith
theorem solution_size (a d ρ f c j : ℝ) :
    limitStress (2*a) d ρ f c j = limitStress a d ρ f c j / 2 := by
  unfold limitStress
  rw [show 2*a*c*(5*j+12)=2*(a*c*(5*j+12)) by ring, mul_comm 2, div_mul_eq_div_div]

end BioProblems.Proofs.IcamCarrierThreshold
