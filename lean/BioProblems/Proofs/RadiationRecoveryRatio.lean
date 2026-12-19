import BioProblems.Statements.RadiationRecoveryRatio

open BioProblems.Statements.RadiationRecoveryRatio

/- controlled_system, cost_functional, cond_control, OCP, fig:model_control and Conclusions
   https://arxiv.org/src/2603.03901 -/
namespace BioProblems.Proofs.RadiationRecoveryRatio
noncomputable section

theorem solution_positive (c₀ A : ℝ) (hc : 0 < c₀) :
    0 < c₀ * Real.exp A := mul_pos hc (Real.exp_pos _)

theorem solution_ratio (r k lam mu g h c u z w : ℝ) (hw : c*z = w) :
    z * (k*(r*(1-h-c)-g*c-lam*u) - (k*r*(1-h-c)-mu*u)) =
      ratioRate k lam mu g u z w := by
  unfold ratioRate gap
  rw [← hw]
  ring

theorem solution_finite_budget (z z₀ e a : ℝ) (hz : z ≤ z₀*e)
    (he : e ≤ a) (hp : 0 ≤ z₀) : z ≤ z₀*a :=
  hz.trans (mul_le_mul_of_nonneg_left he hp)

theorem solution_logistic_barrier (k g d x h : ℝ) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hh : h ≤ 1) (hx : 1 ≤ x) (hd : k*g < d) :
    0 < d*x-k*g*h := by
  have hkg := mul_nonneg hk hg
  have h₁ := mul_le_mul_of_nonneg_left hh hkg
  have h₂ := mul_le_mul_of_nonneg_left hx (le_trans hkg hd.le)
  linarith

theorem solution_taper (d L z₀ : ℝ) (hd : 1 < d) (h : L < z₀*(d-1)) :
    0 < z₀ - L/(d-1) := by
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < d-1)).mpr h)

theorem solution_constant_exception :
    (0:ℝ) < 1/2 ∧ (1:ℝ)/2 ≤ 1 ∧
    (1:ℝ)*(1-1-0)-0*0-0*(1/2) = 0 ∧
    (1:ℝ)/5*(77/2000)<(189/1000)*(1/2) := by norm_num

theorem solution_invasion (r k lam mu g u : ℝ) (hr : 0 < r) (hk : 0 < k) :
    r*(1-(1-mu*u/(k*r)))-g*(1-mu*u/(k*r))-lam*u =
    (gap k lam mu * u - k*g*(1-mu*u/(k*r)))/k := by
  unfold gap
  field_simp
  ring

theorem solution_zero_control (k g c : ℝ) (hk : 0 < k) (hg : 0 < g)
    (hc : 0 < c) : 0*k = 0 ∧ 0 < k*g*c := by
  exact ⟨zero_mul _, by positivity⟩

theorem solution_value_enclosure (constant varying e : ℝ)
    (hc : varying ≤ constant) (he : constant ≤ varying + e) :
    0 ≤ constant-varying ∧ constant-varying ≤ e := by constructor <;> linarith

theorem solution_taper_witness (t : ℝ) (ht : 0 ≤ t) :
    0 < 12/(20+t) ∧ 12/(20+t) ≤ 7/10 ∧
    (1:ℝ) < 12*(23/125) ∧ (20:ℝ)*(77/10000)/(12*(23/125)-1) < 1 := by
  refine ⟨by positivity,?_,by norm_num,by norm_num⟩
  exact (div_le_iff₀ (by positivity : 0 < 20+t)).mpr (by linarith)

theorem solution_terminal_saving (u h M : ℝ) (hp : 0 < h)
    (hm : M*h < u^2) : M*h^2-u^2*h < 0 := by
  nlinarith [mul_lt_mul_of_pos_right hm hp]

theorem solution_zero_rate_boundary (r k mu u : ℝ)
    (_hr : 0 < r) (_hk : 0 < k) (hm : 0 < mu) (hu : 0 < u) :
    r*(1-(1-0*u/r))-0*u = 0 ∧ k*r*(1-(1-0*u/r))-mu*u < 0 := by
  have h := mul_pos hm hu
  simp [h]

end
end BioProblems.Proofs.RadiationRecoveryRatio
