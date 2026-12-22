import BioProblems.Statements.LeukemiaGrowthNoise

noncomputable section
namespace BioProblems.Proofs.LeukemiaGrowthNoise
open BioProblems.Statements.LeukemiaGrowthNoise

theorem solution_positive_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt kernel (Real.exp x+Real.exp (-x)-2) x ∧
    0 < Real.exp x+Real.exp (-x)-2 := by
  constructor
  · unfold kernel
    convert! (((Real.hasDerivAt_exp x).sub (hasDerivAt_id' x).neg.exp).sub
      ((hasDerivAt_id' x).const_mul 2)) using 1
    simp only [Pi.neg_apply]
    ring
  · rw [Real.exp_neg, ← one_div]
    have h := Real.one_lt_exp_iff.mpr hx
    field_simp
    nlinarith [sq_pos_of_pos (show 0 < Real.exp x-1 by linarith)]
theorem solution_identify (a b c d D V U W : ℝ) (hp : a*d-b*c ≠ 0)
    (h : a*D+b*V=a*U+b*W) (j : c*D+d*V=c*U+d*W) : D=U ∧ V=W := by
  constructor
  · apply mul_left_cancel₀ hp
    linear_combination d*h-b*j
  · apply mul_left_cancel₀ hp
    linear_combination a*j-c*h
theorem solution_one_age (a b D V h : ℝ) :
    a*(D+b*h)+b*(V-a*h)=a*D+b*V := by ring
theorem solution_boundary (a b : ℝ) : continuousPart 0=0 ∧ divisionPart 0=0 ∧
    a*continuousPart 0+b*divisionPart 0=0 := by norm_num [continuousPart,divisionPart]
theorem solution_birth_counter (x : ℝ) : -Real.log 2+x+0 ≠ x := by
  linarith [Real.log_pos (by norm_num : (1:ℝ)<2)]
theorem solution_birth_log {x : ℝ} (a : ℝ) (hx : 0 < x) :
    Real.log (x*Real.exp a)=Real.log x+a ∧
    Real.log ((2*x)/2*Real.exp a)=Real.log (2*x)-Real.log 2+a := by
  rw [Real.log_mul hx.ne' (Real.exp_pos a).ne',Real.log_exp,
    Real.log_mul (by positivity : (2*x)/2 ≠ 0) (Real.exp_pos a).ne',
    Real.log_div (by positivity) (by norm_num),Real.log_exp]
  exact ⟨rfl,rfl⟩
theorem solution_time_normalization : (∫ _ : ℝ in (0:ℝ)..2, (3:ℝ)) = 6 ∧
    (∫ _ : ℝ in (0:ℝ)..2, (3:ℝ)) / 2 = 3 := by norm_num
theorem solution_reciprocal : (1:ℝ)/5≠5 ∧ 1/(1/5:ℝ)=5 := by norm_num
theorem solution_kernel {x : ℝ} (hx : 0 < x) : 0 < kernel x := by
  have h : StrictMonoOn kernel (Set.Ici (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · unfold kernel
      fun_prop
    · intro t ht
      rw [interior_Ici] at ht
      have y := solution_positive_deriv (show 0 < t from ht)
      rw [y.1.deriv]
      exact y.2
  simpa [show kernel 0=0 by norm_num [kernel]] using h (show (0:ℝ) ∈ Set.Ici (0:ℝ) by simp) (show x ∈ Set.Ici (0:ℝ) from hx.le) hx

end BioProblems.Proofs.LeukemiaGrowthNoise
