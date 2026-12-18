import BioProblems.Statements.AntigenDelaySwitch

open BioProblems.Statements.AntigenDelaySwitch

/- system:onedelay, incond, existence, trivialss, pmn, cqp, criticaldelay2
   https://arxiv.org/src/1505.02030 -/
namespace BioProblems.Proofs.AntigenDelaySwitch
noncomputable section

theorem solution_linearization (d ρ ψ z f df x y h ω : ℝ) (he : 1-ρ*f+ψ*z=ω) :
    d*((-1+ρ*f-ψ*z)*x-ψ*y+ρ*df*h) = -d*ω*x-d*ψ*y+d*(ρ*df)*h := by
  rw [← he]
  ring

theorem solution_wrong_coefficient :
    (2:ℝ)*(-1+1*(2/3)-1) ≠ -2*(1-1*(2/3)+1*2) ∧
    (1:ℝ)*(1*(1/9)) ≠ 2*(1*(1/9)) := by norm_num

theorem solution_modulus {a b c w u v : ℝ} (h : wave a b c w u v) :
    freq a b c (w^2) = 0 := by
  obtain ⟨hu,hv,hs⟩ := h
  unfold freq
  rw [← hu, show a^2*w^2 = (a*w)^2 by ring, ← hv]
  linear_combination c^2*hs

theorem solution_unique_frequency {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : b < c) :
    ∃! z : ℝ, 0 < z ∧ freq a b c z = 0 := by
  have cp : 0 < c := by linarith
  have h0 : freq a b c 0 < 0 := by unfold freq; nlinarith
  have h1 : 0 < freq a b c c := by
    unfold freq
    nlinarith [show 0 < a^2*c by positivity]
  obtain ⟨z,hz,h⟩ := intermediate_value_Ioo cp.le
    (show ContinuousOn (freq a b c) _ from by unfold freq; fun_prop)
    (show (0:ℝ) ∈ Set.Ioo (freq a b c 0) (freq a b c c) from ⟨h0,h1⟩)
  refine ⟨z,⟨hz.1,h⟩,?_⟩
  rintro y ⟨hy,he⟩
  have hh : 0 < y+z+2*b+a^2 := by linarith [hz.1,sq_nonneg a]
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (show (y-z)*(y+z+2*b+a^2)=0 from by
    unfold freq at he h
    linarith)).resolve_right hh.ne'

theorem solution_crossing {a b z : ℝ} (τ : ℝ) (hb : 0 ≤ b) (hz : 0 < z) :
    0 < -(a-τ*(z+b))*(-a*z)+(2+τ*a)*z*(z+b) := by
  nlinarith [show 0 < z*(a^2+2*(z+b)) by positivity]

theorem solution_zero_root {a b τ : ℝ} (h : a < b*τ) : a-b*τ < 0 := by linarith

end
end BioProblems.Proofs.AntigenDelaySwitch
