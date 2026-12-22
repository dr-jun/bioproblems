import BioProblems.Statements.ThermalBranchBalance
open BioProblems.Statements.ThermalBranchBalance

namespace BioProblems.Proofs.ThermalBranchBalance

/- PMC5771102 · Fig. 1a, Eqs. (1)–(6), bifurcation geometry and phase change · https://pmc.ncbi.nlm.nih.gov/articles/PMC5771102/ -/
theorem solution_capacity (q d f u x : ℝ) (hd : 0 < d) :
    HasDerivAt (enthalpy q d f u) (cap q d f u x) x := by
  unfold enthalpy cap
  convert ((((hasDerivAt_id' x).const_mul q).div_const d).add
    ((hasDerivAt_id' x).const_mul f)).add
    (((((hasDerivAt_id' x).pow 2).const_mul (u-f))).div_const (2*d)) using 1
  all_goals first | rfl | (field_simp; ring)
theorem solution_latent_balance (q d f u : ℝ) (hd : 0 < d) :
    enthalpy q d f u d - enthalpy q d f u 0 = q+d*(f+u)/2 := by
  unfold enthalpy
  field_simp
  ring
theorem solution_latent_missing (q d f u : ℝ) (hd : 0 < d) (hq : 0 < q) :
    enthalpy q d f u d - enthalpy q d f u 0 > d*(f+u)/2 := by
  rw [solution_latent_balance q d f u hd]; linarith
theorem solution_branch (r : ℝ) (hr : 0 < r) (hc : 2*r^3 = 1) :
    (2*r^2)^3 = 2 ∧ 1 < 2*r^2 ∧ 1/(2*r^2) = r := by
  have h : (2*r^2)^3 = 2 := by
    calc (2*r^2)^3 = 2*(2*r^3)^2 := by ring
         _ = 2 := by rw [hc]; norm_num
  refine ⟨h, ?_, ?_⟩
  · by_contra! e
    have hh := pow_le_pow_left₀ (by positivity) e 3
    linarith
  · rw [div_eq_iff (by positivity)]
    linarith
theorem solution_advection (r v t s : ℝ) (hc : 2*r^3 = 1) :
    2*r^2*spatialHeat (r*v) t s = spatialHeat v t s := by
  unfold spatialHeat
  linear_combination (v*(t-s))*hc
theorem solution_parabolic_mean (v R x : ℝ) (hR : 0 < R) :
    HasDerivAt (fun t => 2*v*(t^2 - t^4/(2*R^2))) (2*x*(2*v*(1-(x/R)^2))) x := by
  convert (((hasDerivAt_id' x).pow 2).sub
    (((hasDerivAt_id' x).pow 4).div_const (2*R^2))).const_mul (2*v) using 1
  all_goals first | rfl | (field_simp; ring)
theorem solution_inlet (v R : ℝ) (h : 0 < R) :
    2*v*(R^2 - R^4/(2*R^2)) = R^2*v := by field_simp; ring
theorem solution_table_distance :
    (39.13:ℝ)<41.90 ∧ (41.90:ℝ)<51.90 ∧ (6.81:ℝ)<8.33 ∧ (8.33:ℝ)<9.48 ∧
    (6.81:ℝ)/39.13 < 8.33/41.90 ∧ (9.48:ℝ)/51.90 < 8.33/41.90 := by norm_num
theorem solution_flow_table :
    (44.32:ℝ)>42.59 ∧ (42.59:ℝ)>42 ∧ (42:ℝ)>41.90 ∧ (41.90:ℝ)>41.83 ∧
    (8.56:ℝ)>8.41 ∧ (8.41:ℝ)>8.35 ∧ (8.35:ℝ)>8.33 ∧ (8.33:ℝ)>8.32 := by norm_num
theorem solution_flow_secants :
    ((44.32:ℝ)-42.59)/(0.05-0.01) > (42.59-42)/(0.10-0.05) ∧
    ((42.59:ℝ)-42)/(0.10-0.05) > (42-41.90)/(0.20-0.10) ∧
    ((42:ℝ)-41.90)/(0.20-0.10) > (41.90-41.83)/(0.30-0.20) ∧
    ((8.56:ℝ)-8.41)/(0.05-0.01) > (8.41-8.35)/(0.10-0.05) ∧
    ((8.41:ℝ)-8.35)/(0.10-0.05) > (8.35-8.33)/(0.20-0.10) ∧
    ((8.35:ℝ)-8.33)/(0.20-0.10) > (8.33-8.32)/(0.30-0.20) := by norm_num

end BioProblems.Proofs.ThermalBranchBalance
