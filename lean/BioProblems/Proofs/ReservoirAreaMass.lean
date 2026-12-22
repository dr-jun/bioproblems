import BioProblems.Statements.ReservoirAreaMass
open BioProblems.Statements.ReservoirAreaMass

namespace BioProblems.Proofs.ReservoirAreaMass

/- PMC9610229 · Eqs. 1–4, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9610229/ -/
theorem solution_dimension_counter :
    mass 2 1 1 1 1 1 ≠ flux 1 1 1 1 * 1 := by norm_num [mass,flux]

theorem solution_normalization (A D k C L t : ℝ) (h : 0 < A) :
    mass A D k C L t / A = flux D k C L*t := by
  unfold mass
  field_simp

theorem solution_equality (A D k C L t : ℝ) (h : 0 < flux D k C L) (ht : 0 < t) :
    mass A D k C L t = flux D k C L*t ↔ A = 1 := by
  unfold mass
  rw [mul_left_inj' ht.ne',mul_eq_right₀ h.ne']

theorem solution_identified_product (A D k E v C L t : ℝ)
    (ha : 0 < A) (hc : 0 < C) (hl : 0 < L) (ht : 0 < t) :
    mass A D k C L t = mass A E v C L t ↔ D*k = E*v := by
  unfold mass flux
  rw [mul_left_inj' ht.ne',mul_right_inj' ha.ne',div_left_inj' hl.ne',mul_left_inj' hc.ne']

theorem solution_nonunique (A D k C L t z : ℝ) (hz : 0 < z) :
    mass A (z*D) (k/z) C L t = mass A D k C L t := by
  have h : z*D*(k/z)=D*k := by field_simp
  unfold mass flux
  rw [h]

theorem solution_depletion (A D k C L t W : ℝ) (h : 0 < A * flux D k C L) :
    mass A D k C L t ≤ W ↔ t ≤ W / (A * flux D k C L) := by
  rw [le_div_iff₀ h,mul_comm t]
  rfl

theorem solution_regression (u v : ℝ) :
    (u-(9067/10000)*v)+v = u+(933/10000)*v := by ring

end BioProblems.Proofs.ReservoirAreaMass
