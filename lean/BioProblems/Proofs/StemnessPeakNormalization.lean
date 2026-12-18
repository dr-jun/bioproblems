import BioProblems.Statements.StemnessPeakNormalization

open BioProblems.Statements.StemnessPeakNormalization

namespace BioProblems.Proofs.StemnessPeakNormalization

noncomputable section

theorem solution_counterexample : 1/200 < prolif (11/20) 1 ∧
    2 < sensitizer (prolif (11/20) 1) (1/200) 0 := by
  have he := Real.exp_pos (-(((11:ℝ)/20)^2/(1/100)))
  have h : 1/200 < prolif (11/20) 1 := by
    norm_num [prolif,modeRate] at he ⊢
    linarith
  refine ⟨h, ?_⟩
  unfold sensitizer
  linarith

theorem solution_mode (p k g s c : ℝ) (hp : 0 < p) (hk : 0 < k) (hg : 0 < g)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ modeRate p k g s c ∧ modeRate p k g s c ≤ p/(1+k^4) := by
  unfold modeRate
  have he : Real.exp (-(s^2/g)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨by positivity, le_trans (mul_le_of_le_one_right (by positivity) he) ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc4 : c^4 ≤ 1 := pow_le_one₀ hc hc'
  linarith [mul_le_mul_of_nonneg_left hc4 (show 0 ≤ p*k^4 by positivity)]

theorem solution_bound (s c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ prolif s c ∧ prolif s c ≤ upper ∧ upper < 1/40 := by
  have a := solution_mode (1/200) (1/20) (1/100) s c
    (by norm_num) (by norm_num) (by norm_num) hc hc'
  have b := solution_mode (1/50) (3/10) (1/25) (s-11/20) c
    (by norm_num) (by norm_num) (by norm_num) hc hc'
  exact ⟨add_nonneg a.1 b.1, add_le_add a.2 b.2, by norm_num [upper]⟩

theorem solution_repair (s c φ : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hφ : 0 ≤ φ) (hφ' : φ ≤ 1) :
    1 ≤ sensitizer (prolif s c) upper φ ∧ sensitizer (prolif s c) upper φ ≤ 2 := by
  obtain ⟨h,h',_⟩ := solution_bound s c hc hc'
  have hu : 0 < upper := by norm_num [upper]
  unfold sensitizer
  have hr : 0 ≤ 1-φ := by linarith
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have h1 : prolif s c*(1-φ)/upper ≤ 1 := by
      rw [div_le_one hu]
      nlinarith
    linarith

theorem solution_oer (a b r d : ℝ) (hr : 0 < r) :
    -(a/r)*(r*d)-(b/r^2)*(r*d)^2 = -a*d-b*d^2 := by
  field_simp

/-- A true peak exists. It is bounded but need not equal our envelope. -/
theorem solution_peak :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (1/200 < prolif t 1 ∧ prolif t 1 ≤ upper) ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, prolif s 1 ≤ prolif t 1 := by
  have hc : Continuous (fun s => prolif s 1) := by
    unfold prolif modeRate
    fun_prop (disch := norm_num)
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr zero_le_one) hc.continuousOn
  exact ⟨t, ht, ⟨lt_of_lt_of_le solution_counterexample.1
    (hmax (show (11:ℝ)/20 ∈ Set.Icc 0 1 by norm_num)),
    (solution_bound t 1 zero_le_one le_rfl).2.1⟩, fun _ hs => hmax hs⟩

theorem solution_oxygen (p k g s c : ℝ) (hp : 0 < p) (hk : 0 < k)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    modeRate p k g s c ≤ modeRate p k g s 1 := by
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc4 : c^4 ≤ 1 := pow_le_one₀ hc hc'
  linarith [mul_le_mul_of_nonneg_left hc4 (show 0 ≤ p*k^4 by positivity)]

theorem solution_global :
    ∃ t ∈ Set.Icc (0:ℝ) 1, 1/200 < prolif t 1 ∧ prolif t 1 ≤ upper ∧
      ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1, prolif s c ≤ prolif t 1 := by
  obtain ⟨t,ht,⟨h1,h2⟩,hm⟩ := solution_peak
  refine ⟨t,ht,h1,h2,?_⟩
  intro s hs c hc
  apply le_trans _ (hm s hs)
  unfold prolif
  exact add_le_add (solution_oxygen _ _ _ _ _ (by norm_num) (by norm_num) hc.1 hc.2)
    (solution_oxygen _ _ _ _ _ (by norm_num) (by norm_num) hc.1 hc.2)

end

end BioProblems.Proofs.StemnessPeakNormalization
