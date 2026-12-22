import BioProblems.Statements.RenalAgeContrast
open BioProblems.Statements.RenalAgeContrast

namespace BioProblems.Proofs.RenalAgeContrast

/- PMC11429240 · Methods GFR, Assessment criteria, Tables 2–4, Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11429240/ -/
theorem solution_age (a b w c s z : ℝ) (h : a < b)
    (hw : 0 < w) (hc : 0 < c) (hs : 0 < s) (hz : 0 < z) :
    gfr b w c s z < gfr a w c s z := by
  unfold gfr
  gcongr

theorem solution_interaction (x y u v : ℝ) (hx : 0 < x) (hu : 0 < u) :
    v/u < y/x ↔ v*x < y*u := div_lt_div_iff₀ hu hx

theorem solution_excretion :
    (0.92 : ℝ)/0.66 ≠ 0.14 ∧ (0.92 : ℝ)/0.66 = 46/33 ∧
    ((82:ℝ)/89)/(57/87) = 2378/1691 := by norm_num

theorem solution_rounded (p o : ℝ) (hp : 0.915 ≤ p) (ho : o ≤ 0.665)
    (h : 0 < o) : 1.37 < p/o := by
  rw [lt_div_iff₀ h]; linarith

theorem solution_ackerman :
    (353:ℝ)/336 ≠ 1.16 ∧ (353:ℝ)/336 = 1 + 17/336 ∧
    (3.8:ℝ)/4.7 ≠ 0.87 ∧ (3.8:ℝ)/4.7 = 38/47 ∧
    (2.56:ℝ)/2.52 ≠ 1.12 ∧ (2.56:ℝ)/2.52 = 64/63 ∧
    (6.9:ℝ)/15.1 < 0.5 := by norm_num

theorem solution_impossible (a b r x y q : ℝ) (ha : 0 < a) (hr : 0 < r)
    (bad : b < a*r) (hx : a ≤ x) (hy : y ≤ b) (hq : r ≤ q) :
    y/x ≠ q := by
  apply ne_of_lt
  rw [div_lt_iff₀ (by linarith : 0 < x)]
  nlinarith [mul_le_mul hx hq hr.le (ha.le.trans hx)]

end BioProblems.Proofs.RenalAgeContrast
