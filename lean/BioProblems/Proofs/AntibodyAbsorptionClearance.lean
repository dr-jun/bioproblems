import BioProblems.Statements.AntibodyAbsorptionClearance

noncomputable section
namespace BioProblems.Proofs.AntibodyAbsorptionClearance
open BioProblems.Statements.AntibodyAbsorptionClearance

theorem solution_retention (t o e g h : ℝ) (hg : 0<g) :
    retention (g*t+h) (g*o+h) (g*e+h)=retention t o e := by
  unfold retention
  rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,← mul_sub,← mul_sub,
    mul_left_comm,mul_div_mul_left _ _ hg.ne']
theorem solution_ratio (d f u v : ℝ) (hd : 0<d) (hu : 0<u) (hv : 0<v) :
    exposure d f u / exposure d 1 v = f*v/u := by
  unfold exposure
  field_simp
theorem solution_tradeoff (d f c g : ℝ) (hg : 0<g) :
    exposure d (g*f) (g*c)=exposure d f c := by
  unfold exposure
  rw [mul_left_comm,mul_div_mul_left _ _ hg.ne']
theorem solution_distinct_f : exposure 1 (1/2) (1/4)=exposure 1 1 (1/2) := by
  norm_num [exposure]
theorem solution_clearance_bound {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0<x i)
    (m : ℝ) (hm : 0 < m) (h : ∑ i, x i = n*m) :
    (n : ℝ)*(1000/m) ≤ ∑ i, (1000 / x i) := by
  have step (i : Fin n) : 1000/m-(x i-m)*(1000/m^2) ≤ 1000/x i := by
    have hi := hx i
    field_simp
    nlinarith [sq_nonneg (x i-m)]
  have e := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => step i)
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,h] at e
  simpa using e
theorem solution_table3_conflict {m c : ℝ} (hm : 0 < m) (ha : m≤700) (hc : c≤0.15) :
    c < 1000/m := by
  rw [lt_div_iff₀ hm]
  nlinarith [mul_le_mul_of_nonneg_right hc hm.le]
theorem solution_corrected_range {m : ℝ} (hm : 0 < m) (ha : m≤700) :
    (10:ℝ)/7 ≤ 1000/m := by rw [le_div_iff₀ hm]; linarith
theorem solution_rounded_rows :
    (0.625:ℝ)*1346 < 1000 ∧ (0.375:ℝ)*1514 < 1000 ∧
    (0.35:ℝ)*2177 < 1000 ∧ (4.55:ℝ)*211 < 1000 ∧
    (7:ℝ)*40 < 1000 ∧ (0.975:ℝ)*929 < 1000 ∧
    (1.55:ℝ)*565 < 1000 ∧ (0.15:ℝ)*700 < 1000 ∧
    (0.215:ℝ)*3201 < 1000 ∧ (0.55:ℝ)*1817 < 1000 := by norm_num

end BioProblems.Proofs.AntibodyAbsorptionClearance
