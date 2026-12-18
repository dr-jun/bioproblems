import BioProblems.Statements.GemtuzumabOccupancy

open BioProblems.Statements.GemtuzumabOccupancy

namespace BioProblems.Proofs.GemtuzumabOccupancy

noncomputable section

theorem solution_surface (j p e i r b : ℝ) :
    freeRate j p e r + boundRate j i b = p-e*r-i*b := by
  unfold freeRate boundRate
  ring

theorem solution_exact_error (p e i r b : ℝ) : bias p e i r b = (i-e)*r := by
  unfold bias approxRate
  ring

/-- Sharp one-sided bound when at least a fraction f of total CD33 is occupied. -/
theorem solution_occupancy (p e i r b f : ℝ) (hei : e < i) (hr : 0 ≤ r) :
    0 ≤ bias p e i r b ∧
    (bias p e i r b ≤ (i-e)*(1-f)*(r+b) ↔ f*(r+b) ≤ b) := by
  rw [solution_exact_error, mul_assoc, mul_le_mul_iff_right₀ (sub_pos.mpr hei)]
  exact ⟨mul_nonneg (sub_nonneg.mpr hei.le) hr, by constructor <;> intro h <;> linarith⟩

theorem solution_recover_bound (p e i t d r b : ℝ) (hi : i ≠ e)
    (ht : t = r+b) (hd : d = p-e*r-i*b) :
    b = (p-e*t-d)/(i-e) := by
  rw [ht, hd, eq_div_iff (sub_ne_zero.mpr hi)]
  ring

theorem solution_equal_rates (p e t b : ℝ) :
    p-e*(t-b)-e*b = approxRate p e t := by unfold approxRate; ring

/-- For fixed free drug and h = k_b A, u = k_u, solve both steady balances. -/
theorem solution_equilibrium (p e i h u r b : ℝ) (he : 0 < e) (hi : 0 < i)
    (hh : 0 ≤ h) (hu : 0 ≤ u) (hr : freeRate (h*r-u*b) p e r = 0)
    (hb : boundRate (h*r-u*b) i b = 0) :
    r = p*(u+i)/(e*(u+i)+i*h) ∧ b = p*h/(e*(u+i)+i*h) := by
  have hd : e*(u+i)+i*h ≠ 0 := by positivity
  unfold freeRate at hr
  unfold boundRate at hb
  rw [eq_div_iff hd, eq_div_iff hd]
  constructor
  · linear_combination -(u+i)*hr - u*hb
  · linear_combination -h*hr - (e+h)*hb

end

end BioProblems.Proofs.GemtuzumabOccupancy
