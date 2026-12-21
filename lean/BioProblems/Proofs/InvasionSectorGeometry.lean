import BioProblems.Statements.InvasionSectorGeometry
open BioProblems.Statements.InvasionSectorGeometry

namespace BioProblems.Proofs.InvasionSectorGeometry

/- PMC3245298, Eqs. 1–2, Fig. 4c, Fig. 5c and Table 2 · https://doi.org/10.1371/journal.pcbi.1002314 -/
theorem solution_curvature : areas 0 + areas 2 ≠ 2 * areas 1 := by norm_num [areas]

theorem solution_sector_bound (n : ℕ) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∑ i, x i = 1) (hn : 1 ≤ (n:ℝ)) :
    ∑ i, |x i - 1/(n:ℝ)| ≤ 2*(1-1/(n:ℝ)) := by
  have h0 : (0:ℝ) < n := by linarith
  have ha : 1/(n:ℝ) ≤ 1 := (div_le_one h0).mpr hn
  calc
    _ ≤ ∑ i, (x i + 1/(n:ℝ) - 2*x i*(1/(n:ℝ))) := by
      apply Finset.sum_le_sum
      intro i _
      have h1 : x i ≤ 1 := by
        rw [← h]
        exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
      apply abs_le.mpr
      constructor
      · nlinarith [mul_nonneg (hx i) (sub_nonneg.mpr ha)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (one_div_pos.mpr h0).le]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

theorem solution_area_inverse (z a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2-1=z) (g : b^2-1=z) : a=b := by nlinarith

end BioProblems.Proofs.InvasionSectorGeometry
