import BioProblems.Statements.EpoetinTransitTracking
open BioProblems.Statements.EpoetinTransitTracking

namespace BioProblems.Proofs.EpoetinTransitTracking

/- PMC7577019 · PK and PD models, Eqs. 1–8 and Bayesian fit · https://pmc.ncbi.nlm.nih.gov/articles/PMC7577019/ -/
theorem solution_total (k a b c d e input : ℝ) :
    (input-k*a)+k*(a-b)+k*(b-c)+k*(c-d)+k*(d-e) = input-k*e := by ring

theorem solution_inverse {s k c y : ℝ} (hk : 0 < k) (hc : 0 ≤ c) (hy : y < s) :
    drive s k c = y ↔ c = k*y/(s-y) := by
  unfold drive
  rw [div_eq_iff (by positivity),eq_div_iff (sub_pos.mpr hy).ne']
  constructor <;> intro h <;> linarith

theorem solution_cap {s k c : ℝ} (hs : 0 < s) (hk : 0 < k) (hc : 0 ≤ c) :
    0 ≤ drive s k c ∧ drive s k c < s := by
  unfold drive
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem solution_cyclic (k a b c d e : ℝ) :
    2*(a*(k*(e-a))+b*(k*(a-b))+c*(k*(b-c))+d*(k*(c-d))+e*(k*(d-e))) =
    -k*((a-e)^2+(b-a)^2+(c-b)^2+(d-c)^2+(e-d)^2) := by ring

theorem solution_mass_loss (x r t l : ℝ) (ht : 0 < t) :
    x - (x*r+x*(1-r)/t*(t-l)) = x*(1-r)*l/t := by
  field_simp
  ring

theorem solution_corrected (x r t l : ℝ) (ht : 0 < t) :
    x*r+x*(1-r)/t*((t+l)-l) = x := by field_simp; ring

theorem solution_lag : (1/2:ℝ)+(1-1/2)/2*(2-1) = 3/4 ∧
    (1/2:ℝ)+(1-1/2)/2*(3-1) = 1 := by norm_num

theorem solution_constant {l s c k y : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hc : 0 ≤ c) (hy : y < l*s) :
    drive s k c = y/l ↔ c = k*y/(l*s-y) := by
  have h : y/l < s := by rw [div_lt_iff₀ hl]; nlinarith
  rw [solution_inverse hk hc h]
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr h
  field_simp

end BioProblems.Proofs.EpoetinTransitTracking
