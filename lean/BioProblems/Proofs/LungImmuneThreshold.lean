import BioProblems.Statements.LungImmuneThreshold

open BioProblems.Statements.LungImmuneThreshold

/- 10.1038/s41598-024-66593-x · Eqs. (1)–(2), sensitivity analysis, Theorems 1 and 3–5.
   Machine-checked component of TrackBEight §8. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.LungImmuneThreshold
noncomputable section

theorem solution_instability :
    rzero 1 1 1 1 1 < 1 ∧ (2:ℝ)-1 > 0 ∧ tumor 2 1 1 1 (1/2) 0 = 0 := by
  norm_num [rzero, tumor]

theorem solution_escape (t : ℝ) (h : 0 < t) (hu : t ≤ 1/4) :
    t/2 ≤ tumor 2 1 1 1 t 0 := by unfold tumor; nlinarith

theorem solution_pair (mu rho k l w a g : ℝ) (hk : 0 < k) (hl : 0 < l+w) :
    (a-g < 0 ∧ mu*rho/(l+w)-k < 0) ↔ a < g ∧ rzero mu rho k l w < 1 := by
  unfold rzero
  rw [sub_neg, sub_neg, div_lt_iff₀ hl, div_lt_iff₀ (mul_pos hk hl), one_mul]

theorem solution_sensitivity (mu rho k l w t : ℝ) (hk : 0 < k) (hl : 0 < l+w)
    (hr : 0 < rho) (ht : 0 < t) : rzero mu rho k l w < rzero (mu+t) rho k l w := by
  unfold rzero
  exact div_lt_div_of_pos_right (by nlinarith) (mul_pos hk hl)

theorem solution_balance (a b g f t c rho d k mu w l i j z r s q : ℝ) :
    tumor a b g f t c + (f*c*t+rho*c*d-k*c) + (mu-rho*c*d-w*d-l*d)
    + (l*d-r*i) + (r*i-s*j) + (s*j-q*z) =
    a*t*(1-b*t)-g*t-k*c+mu-w*d-q*z := by unfold tumor; ring

theorem solution_initial_obstruction (B : ℝ) (hb : 0 < B) :
    B/(1-1/2) * 1 ≠ tumor 1 1 1 1 1 1 := by
  norm_num [tumor]
  linarith

theorem solution_extra_factor : (2:ℝ)*(1/2) - 1*2*1 ≠ 0 ∧ 2*(1/2:ℝ)-1*1 = 0 := by
  norm_num

theorem solution_dissipation (a b g f t c rho d k w D : ℝ) (hd : 0 < d) :
    tumor a b g f t c + (f*c*t+rho*c*d-k*c) + (1-D/d)*(w*D-rho*c*d-w*d) =
    (a-g)*t-a*b*t^2+(rho*D-k)*c-w*(d-D)^2/d := by
  unfold tumor
  field_simp
  ring

end
end BioProblems.Proofs.LungImmuneThreshold
