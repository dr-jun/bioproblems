import BioProblems.Statements.CytokinePulses
open BioProblems.Statements.CytokinePulses

/- Equations (1)–(13), Theorems 1–4, Sections 3–4, including text after Theorem 3.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5700558.1/PMC5700558.1.xml -/
namespace BioProblems.Proofs.CytokinePulses
noncomputable section

theorem solution_cycle (a d : ℝ) (ha : a < 1) :
    ∀ z : ℝ, a*z+d=z ↔ z=d/(1-a) := by
  intro z
  rw [eq_div_iff (sub_pos.mpr ha).ne']
  constructor <;> intro h <;> linarith
theorem solution_threshold (r τ μ m δ d : ℝ) (hm : 0 < m) (hu : 0 < μ) (hd : 0 < δ) :
    (Real.exp (expo r τ μ m δ d) < 1 ↔ r*τ*μ*m/δ < d) ∧
    (Real.exp (expo r τ μ m δ d) = 1 ↔ r*τ*μ*m/δ = d) := by
  unfold expo
  rw [Real.exp_lt_one_iff, Real.exp_eq_one_iff, sub_neg,sub_eq_zero,
    lt_div_iff₀ (mul_pos hm hu),eq_div_iff (mul_pos hm hu).ne',
    div_lt_iff₀ hd,div_eq_iff hd.ne']
  constructor <;> constructor <;> intro h <;> linarith
theorem solution_text_error :
    (1:ℝ)*1*1*1*1/4 < 1/2 ∧ 0 < expo 1 1 1 1 1 (1/2) := by norm_num [expo]
theorem solution_untreated (a k K b : ℝ) (hk : 0 < k) (hK : 0 < K) :
    b*K/(k+K) > a ↔ b > a*(k+K)/K := by
  change a < _ ↔ _ < b
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ hK]
theorem solution_cubic (A B C E F μ x : ℝ) :
    (x-A)*x*(x+μ)+B*(C*F+x*E) =
    x^3+(μ-A)*x^2+(B*E-μ*A)*x+B*C*F := by ring

theorem solution_critical (r K m : ℝ) (hr : 0 < r) (hk : 0 < K) (hm : 0 < m) :
    0 < r/m-r/K ↔ m < K := by
  rw [sub_pos,div_lt_div_iff₀ hk hm]
  exact mul_lt_mul_iff_right₀ hr

-- At x=1,y=4,z=2 with parameters specified in the audit, the fast
-- variable cannot be eliminated when testing stability.
theorem solution_reduction_fails :
    (-1/2:ℝ) - 1/2*1/1 < 0 ∧ (0:ℝ) < 1/2*8*(1/2) ∧
    ((1:ℝ)-(-1/2))*(1/2*1-1*(-1/2)) < 1/2*8*(1/2) := by norm_num

theorem solution_pre_post (a d : ℝ) (ha : a < 1) :
    d/(1-a) = a*d/(1-a)+d := by
  field_simp [(sub_pos.mpr ha).ne']
  ring

end
end BioProblems.Proofs.CytokinePulses
