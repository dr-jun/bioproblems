import BioProblems.Statements.SkinFluorRatio
open BioProblems.Statements.SkinFluorRatio

namespace BioProblems.Proofs.SkinFluorRatio

/- PMC3183248 · Methods Eq 1, in vivo quantification and spectral detection · https://pmc-oa-opendata.s3.amazonaws.com/PMC3183248.1/PMC3183248.1.xml -/
theorem solution_gain (a b c k t : ℝ) (hc : c ≠ 0) (hk : k ≠ 0) :
    ratio (k*a+t) (k*b+t) (k*c) = ratio a b c := by
  unfold ratio
  field_simp
  ring

theorem solution_noise (a b c u v w : ℝ) (hc : c ≠ 0) (hw : c+w ≠ 0) :
    ratio (a+u) (b+v) (c+w) - ratio a b c = (u-v-w*ratio a b c)/(c+w) := by
  unfold ratio
  field_simp
  ring

theorem solution_injective (a b c d x y : ℝ) (hx : c*x+d ≠ 0)
    (hy : c*y+d ≠ 0) (hne : a*d ≠ b*c) (he : cal a b c d x = cal a b c d y) :
    x=y := by
  unfold cal at he
  rw [div_eq_div_iff hx hy] at he
  have h : (a*d-b*c)*(x-y) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

theorem solution_flat (a b c d x y : ℝ) (hx : c*x+d ≠ 0)
    (hy : c*y+d ≠ 0) (he : a*d=b*c) : cal a b c d x = cal a b c d y := by
  unfold cal
  rw [div_eq_div_iff hx hy]
  linear_combination (x-y)*he

theorem solution_nontrivial : cal 2 2 1 1 0 = cal 2 2 1 1 1 ∧ (0:ℝ)≠1 := by norm_num [cal]

theorem solution_undefined (a b : ℝ) (h : a ≠ b) : ¬ ∃ q : ℝ, a-b=q*0 := by
  simp [sub_ne_zero.mpr h]

end BioProblems.Proofs.SkinFluorRatio
