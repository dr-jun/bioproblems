import BioProblems.Statements.OrganoidFissionBalance

open BioProblems.Statements.OrganoidFissionBalance

namespace BioProblems.Proofs.OrganoidFissionBalance

noncomputable section

open intervalIntegral

/-- At each event, the two daughters replace one parent. -/
theorem solution_weak_balance (y q : ℝ) (φ : ℝ → ℝ) (a b : ℝ)
    (h : ∀ z, φ z = a+b*z) : φ (q*y) + φ ((1-q)*y) - φ y = a := by
  simp only [h]
  ring

theorem solution_inner (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    innerGain x = x-x^2 := by
  unfold innerGain
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hn : ∀ q ∈ Set.uIcc x 1, q ≠ 0 := by
    rw [Set.uIcc_of_le h1]
    exact fun q hq => (h.trans_le hq.1).ne'
  rw [integral_eq_sub_of_hasDerivAt (f := fun q : ℝ => -(x^2)/q)]
  · field_simp
    ring
  · intro q hq
    have hq0 := hn q hq
    convert (hasDerivAt_const q (-(x^2))).div (hasDerivAt_id' q) hq0 using 1 <;>
      first | rfl | ring
  · exact ContinuousOn.intervalIntegrable (by
      exact (continuousOn_const.div continuousOn_id hn).pow 2)

theorem solution_printed (s : ℝ) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    rawGain s = 1/6-s^2/2+s^3/3 := by
  have he : rawGain s = ∫ x in s..1, (x-x^2) := by
    apply integral_congr
    rw [Set.uIcc_of_le h1]
    exact fun x hx => solution_inner x (hs.trans hx.1) hx.2
  rw [he, integral_sub (by exact continuous_id.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => x^2) by fun_prop).intervalIntegrable _ _), integral_id, integral_pow]
  norm_num
  ring

theorem solution_corrected (s : ℝ) : netGain s = 1-2*s^2 := by
  unfold netGain
  rw [integral_const_mul, integral_id]
  ring

theorem solution_counterexample : rawGain 1 = 0 ∧ netGain 1 = -1 ∧
    rawGain (1/2) = 1/12 ∧ netGain (1/2) = 1/2 := by
  rw [solution_printed 1 zero_le_one le_rfl, solution_printed (1/2)
    (by norm_num) (by norm_num), solution_corrected, solution_corrected]
  norm_num

theorem solution_size_violation :
    (∫ s in (0:ℝ)..1, s*rawGain s) = 1/40 := by
  have he : (∫ s in (0:ℝ)..1, s*rawGain s) =
      ∫ s in (0:ℝ)..1, (s/6-s^3/2+s^4/3) := by
    apply integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro s hs
    dsimp only
    rw [solution_printed s hs.1 hs.2]
    ring
  rw [he, integral_add (by exact (show Continuous (fun x : ℝ => x/6-x^3/2) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => x^4/3) by fun_prop).intervalIntegrable _ _),
    integral_sub (by exact (show Continuous (fun x : ℝ => x/6) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => x^3/2) by fun_prop).intervalIntegrable _ _),
    integral_div, integral_div, integral_div, integral_id, integral_pow, integral_pow]
  norm_num

theorem solution_size_conservation :
    (∫ s in (0:ℝ)..1, s*netGain s) = 0 := by
  have he : (∫ s in (0:ℝ)..1, s*netGain s) = ∫ s in (0:ℝ)..1, (s-2*s^3) := by
    apply integral_congr
    intro s _
    dsimp only
    rw [solution_corrected]
    ring
  rw [he, integral_sub ((show Continuous (fun x : ℝ => x) by fun_prop).intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => 2*x^3) by fun_prop).intervalIntegrable _ _),
    integral_const_mul, integral_pow, integral_id]
  norm_num

theorem solution_count :
    (∫ s in (0:ℝ)..1, netGain s) = ∫ s in (0:ℝ)..1, s^2 := by
  simp_rw [solution_corrected]
  rw [integral_sub (continuous_const.intervalIntegrable _ _)
    (by exact (show Continuous (fun x : ℝ => 2*x^2) by fun_prop).intervalIntegrable _ _),
    integral_const_mul, integral_pow, integral_const]
  norm_num

end

end BioProblems.Proofs.OrganoidFissionBalance
