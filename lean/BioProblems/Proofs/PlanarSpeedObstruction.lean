import BioProblems.Statements.PlanarSpeedObstruction
open BioProblems.Statements.PlanarSpeedObstruction

namespace BioProblems.Proofs.PlanarSpeedObstruction

/- Traveling-wave scenario, derivation_of_boundary, gamma_threshold_traveling, nonlinear_functional_map, thm:traveling_wave_bifurcation
   https://arxiv.org/src/2608.30796 -/

open Filter Topology
theorem solution_actual_speed (s v : ℝ) (h : 0 < v) :
    graphSpeed s v = v ↔ s = 0 := by
  unfold graphSpeed
  constructor
  · intro t
    have q : s^2 * v = 0 := by linarith
    nlinarith [(mul_eq_zero.mp q).resolve_right h.ne']
  · rintro rfl
    ring

theorem solution_threshold : ∃ b ∈ Set.Ioo (0:ℝ) 1, neutralTest b = 0 := by
  have h : Continuous neutralTest := by unfold neutralTest; fun_prop
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rp := Real.sqrt_nonneg 2
  have h₀ : neutralTest 0 < 0 := by norm_num [neutralTest]
  have h₁ : 0 < neutralTest 1 := by
    unfold neutralTest
    norm_num
    have t : Real.sqrt 2 < 3/2 := by nlinarith
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt 2) r]
  exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1)
    h.continuousOn (show (0:ℝ) ∈ Set.Ioo (neutralTest 0) (neutralTest 1) from ⟨h₀,h₁⟩)

theorem solution_constant_mode (b R : ℝ) (hb : 0 < b) (hu : b < 1)
    (hr : 1 < R) (ht : R < 2) :
    meanDefect b R < 0 ∧ meanDefect b R + frontSpeed b/2 > 0 := by
  have hp : 0 < R := by linarith
  unfold meanDefect frontSpeed
  constructor
  · rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · field_simp
    nlinarith [mul_pos hb (sub_pos.mpr hr)]

theorem solution_no_zero_branch (b : ℝ) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (F : ℕ → ℝ) (ha : Tendsto F atTop (𝓝 (meanDefect b (Real.sqrt 2)))) :
    ¬ (∀ᶠ n in atTop, F n = 0) := by
  intro he
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr' := Real.sqrt_nonneg 2
  have hn := (solution_constant_mode b (Real.sqrt 2) hb.1 hb.2
    (by nlinarith) (by nlinarith)).1
  have hz : Tendsto F atTop (𝓝 0) := tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact hn.ne (tendsto_nhds_unique ha hz)

end BioProblems.Proofs.PlanarSpeedObstruction
