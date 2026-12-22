import BioProblems.Statements.PaeoniflorinExposureAudit

namespace BioProblems.Proofs.PaeoniflorinExposureAudit

/- PMC6713085 · Intestinal transport, metabolic stability, Table 1 and Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6713085/ -/
open BioProblems.Statements.PaeoniflorinExposureAudit

theorem solution_identifiability (d f c z : ℝ) (hz : z ≠ 0) :
    exposure d (z*f) (z*c) = exposure d f c := by
  unfold exposure
  rw [mul_left_comm, mul_div_mul_left _ _ hz]

theorem solution_support (d m x : ℝ) (hd : 0 < d) (hx : 0 < x) :
    d*(2*m-x) ≤ m^2*apparent d x := by
  unfold apparent
  rw [← mul_div_assoc,le_div_iff₀ hx]
  nlinarith [mul_nonneg hd.le (sq_nonneg (x-m))]

theorem solution_mean_bound {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (d m c : ℝ) (hd : 0 < d) (hm : 0 < m) (hn : 0 < (s.card:ℝ))
    (hx : ∀ i ∈ s, 0 < x i) (ha : ∑ i ∈ s, x i = s.card*m)
    (hc : ∑ i ∈ s, apparent d (x i) = s.card*c) : d ≤ m*c := by
  have h := Finset.sum_le_sum (fun i hi => solution_support d m (x i) hd (hx i hi))
  rw [← Finset.mul_sum,← Finset.mul_sum, Finset.sum_sub_distrib,ha,hc,Finset.sum_const,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn hm)
  linarith

theorem solution_table :
    (282025:ℝ)/1000*(36515/1000)<20000 ∧
    (202295:ℝ)/1000*(49755/1000)<20000 := by norm_num

theorem solution_inconsistent (m c : ℝ) (hc : 0 < c)
    (h : (m ≤ 282025/1000 ∧ c ≤ 36515/1000) ∨
         (m ≤ 202295/1000 ∧ c ≤ 49755/1000)) : ¬ (20000 ≤ m*c) := by
  rcases h with h|h
  · exact not_le.mpr (lt_of_le_of_lt (mul_le_mul h.1 h.2 hc.le (by positivity)) solution_table.1)
  · exact not_le.mpr (lt_of_le_of_lt (mul_le_mul h.1 h.2 hc.le (by positivity)) solution_table.2)

theorem solution_units (flux area conc : ℝ) :
    flux / (area * (conc / 1000)) = 1000 * (flux / (area * conc)) := by
  rw [← mul_div_assoc,div_div_eq_mul_div]
  ring

end BioProblems.Proofs.PaeoniflorinExposureAudit
