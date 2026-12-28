import BioProblems.Statements.BasalGangliaCortexThalamusBifurcation

/-!
# Formal Proofs for the 7-Population Cortex-Basal Ganglia-Thalamus (BGCT) Bifurcation & Potential Landscape Model

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering Hill response calculus & exact inflection peak, globally attracting compact trapping box,
exact Liouville divergence contraction, feedback-loop parity & equilibrium elimination, Jin Wang
potential landscape & topological parity, and 4 verbatim published errata audited directly against
`PMC8675854.xml` for Yan, Liu & Bi (2021, *IET Systems Biology* 15(3):101-109).
-/

namespace BioProblems.BasalGangliaCortexThalamusBifurcation

noncomputable section

/-! ### Suite 1: Hill Activation Calculus, Monotonicity & Exact Inflection Peak (`n = 2`) -/

theorem solution_hill2_calculus_and_inflection :
    (∀ s x : ℝ, 0 < s →
      0 ≤ hill2 s x ∧ hill2 s x < 1 ∧ hill2 s (-x) = hill2 s x ∧ hill2 s s = 1 / 2) ∧
    (∀ s x : ℝ, 0 < s →
      HasDerivAt (hill2 s) (2 * s ^ 2 * x / (s ^ 2 + x ^ 2) ^ 2) x) ∧
    (∀ s x1 x2 : ℝ, 0 < s → 0 ≤ x1 → x1 < x2 → hill2 s x1 < hill2 s x2) ∧
    (∀ s x : ℝ, 0 < s → 0 ≤ x →
      2 * s ^ 2 * x / (s ^ 2 + x ^ 2) ^ 2 ≤ 3 * Real.sqrt 3 / (8 * s)) ∧
    (∀ s : ℝ, 0 < s →
      2 * s ^ 2 * (s / Real.sqrt 3) / (s ^ 2 + (s / Real.sqrt 3) ^ 2) ^ 2 =
        3 * Real.sqrt 3 / (8 * s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s x hs
    unfold hill2
    have hden : 0 < s ^ 2 + x ^ 2 := by positivity
    refine ⟨by positivity, (div_lt_one hden).mpr (by nlinarith), by ring, ?_⟩
    have hs2 : s ^ 2 ≠ 0 := by positivity
    field_simp [hs2]; ring
  · intro s x hs
    unfold hill2
    have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow (2 : ℕ) x)
    have hden : HasDerivAt (fun u : ℝ => s ^ 2 + u ^ 2) (2 * x) x :=
      hnum.const_add (s ^ 2)
    have hne : s ^ 2 + x ^ 2 ≠ 0 := by positivity
    refine (HasDerivAt.fun_div hnum hden hne).congr_deriv ?_
    ring
  · intro s x1 x2 hs hx1 hlt
    unfold hill2
    have h1 : 0 < s ^ 2 + x1 ^ 2 := by positivity
    have h2 : 0 < s ^ 2 + x2 ^ 2 := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    have hdiff : x2 ^ 2 * (s ^ 2 + x1 ^ 2) - x1 ^ 2 * (s ^ 2 + x2 ^ 2) =
        s ^ 2 * (x2 - x1) * (x2 + x1) := by ring
    have hpos : 0 < s ^ 2 * (x2 - x1) * (x2 + x1) :=
      mul_pos (mul_pos (sq_pos_of_pos hs) (by linarith)) (by linarith)
    linarith
  · intro s x hs hx
    have hden : 0 < (s ^ 2 + x ^ 2) ^ 2 := by positivity
    have h8s : 0 < 8 * s := by positivity
    rw [div_le_div_iff₀ hden h8s]
    have hLHS_nn : 0 ≤ 2 * s ^ 2 * x * (8 * s) := by positivity
    have hRHS_nn : 0 ≤ 3 * Real.sqrt 3 * (s ^ 2 + x ^ 2) ^ 2 := by positivity
    have hsq : (2 * s ^ 2 * x * (8 * s)) ^ 2 ≤ (3 * Real.sqrt 3 * (s ^ 2 + x ^ 2) ^ 2) ^ 2 := by
      have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hrew : (3 * Real.sqrt 3 * (s ^ 2 + x ^ 2) ^ 2) ^ 2 -
          (2 * s ^ 2 * x * (8 * s)) ^ 2 =
          (3 * x ^ 2 - s ^ 2) ^ 2 * (3 * x ^ 4 + 14 * s ^ 2 * x ^ 2 + 27 * s ^ 4) := by
        calc (3 * Real.sqrt 3 * (s ^ 2 + x ^ 2) ^ 2) ^ 2 - (2 * s ^ 2 * x * (8 * s)) ^ 2
            = 9 * (Real.sqrt 3) ^ 2 * (s ^ 2 + x ^ 2) ^ 4 - 256 * s ^ 6 * x ^ 2 := by ring
          _ = 27 * (s ^ 2 + x ^ 2) ^ 4 - 256 * s ^ 6 * x ^ 2 := by rw [h3]; ring
          _ = (3 * x ^ 2 - s ^ 2) ^ 2 * (3 * x ^ 4 + 14 * s ^ 2 * x ^ 2 + 27 * s ^ 4) := by ring
      have hnn : 0 ≤ (3 * x ^ 2 - s ^ 2) ^ 2 * (3 * x ^ 4 + 14 * s ^ 2 * x ^ 2 + 27 * s ^ 4) := by
        positivity
      linarith
    nlinarith
  · intro s hs
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have hsne : s ≠ 0 := ne_of_gt hs
    have hsq : (s / Real.sqrt 3) ^ 2 = s ^ 2 / 3 := by
      rw [div_pow, h3]
    rw [hsq]
    have hsum : s ^ 2 + s ^ 2 / 3 = 4 * s ^ 2 / 3 := by ring
    rw [hsum]
    field_simp [h3ne, hsne]
    nlinarith [h3]

/-! ### Suite 2: Globally Attracting Compact Trapping Box & Volume Contraction (`Eqs. 1-7`) -/

theorem solution_bgct_trapping_box_and_volume_contraction :
    (∀ (p : BGCTParams) (x : Fin 7 → ℝ),
      (∀ i, 0 < p.C i ∧ 0 < p.R i) → 0 < p.s →
      0 ≤ p.T16 → 0 ≤ p.T21 → 0 ≤ p.T26 → 0 ≤ p.T31 → 0 ≤ p.T36 →
      0 ≤ p.T42 → 0 ≤ p.T45 → 0 ≤ p.T47 → 0 ≤ p.T53 → 0 ≤ p.T57 →
      0 ≤ p.T64 → 0 ≤ p.T71 → 0 ≤ p.T75 →
      ∀ i : Fin 7,
        (x i ≤ boxLower p i → 0 ≤ bgctRHS p x i) ∧
        (boxUpper p i ≤ x i → bgctRHS p x i ≤ 0)) ∧
    (∀ (p : BGCTParams), (∀ i, 0 < p.C i ∧ 0 < p.R i) → bgctDivergence p < 0) ∧
    (∀ t42 t53 : ℝ, bgctDivergence (table1Params t42 t53) = -1750 / 1503) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p x hCR hs h16 h21 h26 h31 h36 h42 h45 h47 h53 h57 h64 h71 h75 i
    have hH : ∀ u : ℝ, 0 ≤ hill2 p.s u ∧ hill2 p.s u ≤ 1 := fun u =>
      ⟨(solution_hill2_calculus_and_inflection.1 p.s u hs).1,
       le_of_lt (solution_hill2_calculus_and_inflection.1 p.s u hs).2.1⟩
    match i with
    | 0 =>
      have hC := (hCR 0).1; have hR := (hCR 0).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 0 / p.R 0 ≤ p.I 0 := (div_le_iff₀ hR).mpr (by linarith)
        have ht : 0 ≤ p.T16 * hill2 p.s (x 5) := mul_nonneg h16 (hH (x 5)).1
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 0 + p.T16 ≤ x 0 / p.R 0 := (le_div_iff₀ hR).mpr (by linarith)
        have ht : p.T16 * hill2 p.s (x 5) ≤ p.T16 := by nlinarith [(hH (x 5)).2]
        linarith
    | 1 =>
      have hC := (hCR 1).1; have hR := (hCR 1).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 1 / p.R 1 ≤ p.I 1 + p.Dinput := (div_le_iff₀ hR).mpr (by linarith)
        have ht1 : 0 ≤ p.T21 * hill2 p.s (x 0) := mul_nonneg h21 (hH (x 0)).1
        have ht2 : 0 ≤ p.T26 * hill2 p.s (x 5) := mul_nonneg h26 (hH (x 5)).1
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 1 + p.T21 + p.T26 + p.Dinput ≤ x 1 / p.R 1 := (le_div_iff₀ hR).mpr (by linarith)
        have ht1 : p.T21 * hill2 p.s (x 0) ≤ p.T21 := by nlinarith [(hH (x 0)).2]
        have ht2 : p.T26 * hill2 p.s (x 5) ≤ p.T26 := by nlinarith [(hH (x 5)).2]
        linarith
    | 2 =>
      have hC := (hCR 2).1; have hR := (hCR 2).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 2 / p.R 2 ≤ p.I 2 - p.Dinput := (div_le_iff₀ hR).mpr (by linarith)
        have ht1 : 0 ≤ p.T31 * hill2 p.s (x 0) := mul_nonneg h31 (hH (x 0)).1
        have ht2 : 0 ≤ p.T36 * hill2 p.s (x 5) := mul_nonneg h36 (hH (x 5)).1
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 2 + p.T31 + p.T36 - p.Dinput ≤ x 2 / p.R 2 := (le_div_iff₀ hR).mpr (by linarith)
        have ht1 : p.T31 * hill2 p.s (x 0) ≤ p.T31 := by nlinarith [(hH (x 0)).2]
        have ht2 : p.T36 * hill2 p.s (x 5) ≤ p.T36 := by nlinarith [(hH (x 5)).2]
        linarith
    | 3 =>
      have hC := (hCR 3).1; have hR := (hCR 3).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 3 / p.R 3 ≤ p.I 3 - p.T42 - p.T45 := (div_le_iff₀ hR).mpr (by linarith)
        have ht7 : 0 ≤ p.T47 * hill2 p.s (x 6) := mul_nonneg h47 (hH (x 6)).1
        have ht2 : p.T42 * hill2 p.s (x 1) ≤ p.T42 := by nlinarith [(hH (x 1)).2]
        have ht5 : p.T45 * hill2 p.s (x 4) ≤ p.T45 := by nlinarith [(hH (x 4)).2]
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 3 + p.T47 ≤ x 3 / p.R 3 := (le_div_iff₀ hR).mpr (by linarith)
        have ht7 : p.T47 * hill2 p.s (x 6) ≤ p.T47 := by nlinarith [(hH (x 6)).2]
        have ht2 : 0 ≤ p.T42 * hill2 p.s (x 1) := mul_nonneg h42 (hH (x 1)).1
        have ht5 : 0 ≤ p.T45 * hill2 p.s (x 4) := mul_nonneg h45 (hH (x 4)).1
        linarith
    | 4 =>
      have hC := (hCR 4).1; have hR := (hCR 4).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 4 / p.R 4 ≤ p.I 4 - p.T53 := (div_le_iff₀ hR).mpr (by linarith)
        have ht7 : 0 ≤ p.T57 * hill2 p.s (x 6) := mul_nonneg h57 (hH (x 6)).1
        have ht3 : p.T53 * hill2 p.s (x 2) ≤ p.T53 := by nlinarith [(hH (x 2)).2]
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 4 + p.T57 ≤ x 4 / p.R 4 := (le_div_iff₀ hR).mpr (by linarith)
        have ht7 : p.T57 * hill2 p.s (x 6) ≤ p.T57 := by nlinarith [(hH (x 6)).2]
        have ht3 : 0 ≤ p.T53 * hill2 p.s (x 2) := mul_nonneg h53 (hH (x 2)).1
        linarith
    | 5 =>
      have hC := (hCR 5).1; have hR := (hCR 5).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 5 / p.R 5 ≤ p.I 5 - p.T64 := (div_le_iff₀ hR).mpr (by linarith)
        have ht4 : p.T64 * hill2 p.s (x 3) ≤ p.T64 := by nlinarith [(hH (x 3)).2]
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 5 ≤ x 5 / p.R 5 := (le_div_iff₀ hR).mpr (by linarith)
        have ht4 : 0 ≤ p.T64 * hill2 p.s (x 3) := mul_nonneg h64 (hH (x 3)).1
        linarith
    | 6 =>
      have hC := (hCR 6).1; have hR := (hCR 6).2
      constructor <;> intro hx <;> simp only [bgctRHS, boxLower, boxUpper] at hx ⊢
      · apply mul_nonneg (by positivity)
        have hxR : x 6 / p.R 6 ≤ p.I 6 - p.T75 := (div_le_iff₀ hR).mpr (by linarith)
        have ht1 : 0 ≤ p.T71 * hill2 p.s (x 0) := mul_nonneg h71 (hH (x 0)).1
        have ht5 : p.T75 * hill2 p.s (x 4) ≤ p.T75 := by nlinarith [(hH (x 4)).2]
        linarith
      · apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        have hxR : p.I 6 + p.T71 ≤ x 6 / p.R 6 := (le_div_iff₀ hR).mpr (by linarith)
        have ht1 : p.T71 * hill2 p.s (x 0) ≤ p.T71 := by nlinarith [(hH (x 0)).2]
        have ht5 : 0 ≤ p.T75 * hill2 p.s (x 4) := mul_nonneg h75 (hH (x 4)).1
        linarith
  · intro p hCR
    unfold bgctDivergence
    have hpos : 0 < ∑ i : Fin 7, 1 / (p.C i * p.R i) :=
      Finset.sum_pos (fun i _ => by have := (hCR i).1; have := (hCR i).2; positivity)
        ⟨0, Finset.mem_univ 0⟩
    linarith
  · intro t42 t53
    unfold bgctDivergence table1Params
    simp only [Fin.sum_univ_seven]
    norm_num

/-! ### Suite 3: Feedback-Loop Parity, Equilibrium Elimination & Dopamine Polarity (`Eqs. 1-7`) -/

theorem solution_feedback_loop_parity_and_dopamine_polarity :
    (((1 : ℝ) * (-1) * (-1) * 1 = 1) ∧
      ((1 : ℝ) * (-1) * (-1) * (-1) * 1 = -1) ∧
      ((-1 : ℝ) * 1 = -1) ∧
      ((1 : ℝ) * 1 * (-1) * 1 = -1)) ∧
    (∀ (p : BGCTParams) (x : Fin 7 → ℝ),
      0 < p.C 0 → 0 < p.R 0 → 0 < p.C 5 → 0 < p.R 5 →
      bgctRHS p x 0 = 0 → bgctRHS p x 5 = 0 →
      x 5 = eqThalamus p (x 3) ∧ x 0 = eqCortex p (x 3)) ∧
    (∀ (p : BGCTParams) (x : Fin 7 → ℝ) (D1 D2 : ℝ),
      0 < p.C 1 → 0 < p.C 2 → D1 < D2 →
      bgctRHS { p with Dinput := D1 } x 1 < bgctRHS { p with Dinput := D2 } x 1 ∧
      bgctRHS { p with Dinput := D2 } x 2 < bgctRHS { p with Dinput := D1 } x 2) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p x hC0 hR0 hC5 hR5 h0 h5
    simp only [bgctRHS] at h0 h5
    have hC0ne : 1 / p.C 0 ≠ 0 := by positivity
    have hC5ne : 1 / p.C 5 ≠ 0 := by positivity
    have hR0ne : p.R 0 ≠ 0 := ne_of_gt hR0
    have hR5ne : p.R 5 ≠ 0 := ne_of_gt hR5
    have heq5 : p.I 5 - x 5 / p.R 5 - p.T64 * hill2 p.s (x 3) = 0 :=
      (mul_eq_zero.mp h5).resolve_left hC5ne
    have hx5 : x 5 = eqThalamus p (x 3) := by
      unfold eqThalamus
      have hdiv : x 5 / p.R 5 = p.I 5 - p.T64 * hill2 p.s (x 3) := by linarith
      rw [mul_comm]
      exact (div_eq_iff hR5ne).mp hdiv
    have heq0 : p.I 0 - x 0 / p.R 0 + p.T16 * hill2 p.s (x 5) = 0 :=
      (mul_eq_zero.mp h0).resolve_left hC0ne
    have hx0 : x 0 = eqCortex p (x 3) := by
      unfold eqCortex
      rw [← hx5]
      have hdiv : x 0 / p.R 0 = p.I 0 + p.T16 * hill2 p.s (x 5) := by linarith
      rw [mul_comm]
      exact (div_eq_iff hR0ne).mp hdiv
    exact ⟨hx5, hx0⟩
  · intro p x D1 D2 hC1 hC2 hD
    simp only [bgctRHS]
    constructor
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith
    · apply mul_lt_mul_of_pos_left _ (by positivity)
      linarith

/-! ### Suite 4: Jin Wang Potential Landscape & Codimension-Two Region Parity (`P18`, `P33`) -/

theorem solution_potential_landscape_and_region_topology :
    (∀ P1 P2 : ℝ, 0 < P1 → 0 < P2 →
      (P2 < P1 ↔ potentialLandscape P1 < potentialLandscape P2) ∧
      barrierHeight P1 P2 = Real.log (P1 / P2) ∧
      (P2 < P1 → 0 < barrierHeight P1 P2)) ∧
    (∀ r : Region12,
      ((regionCounts r).1 + (regionCounts r).2.1) % 2 = 1 ∧
      1 ≤ (regionCounts r).1 + (regionCounts r).2.2) := by
  refine ⟨?_, ?_⟩
  · intro P1 P2 h1 h2
    refine ⟨?_, ?_, ?_⟩
    · unfold potentialLandscape
      constructor
      · intro hlt; linarith [Real.log_lt_log h2 hlt]
      · intro hlt
        have hl : Real.log P2 < Real.log P1 := by linarith
        exact (Real.log_lt_log_iff h2 h1).mp hl
    · unfold barrierHeight potentialLandscape
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
      ring
    · intro hlt
      unfold barrierHeight potentialLandscape
      linarith [Real.log_lt_log h2 hlt]
  · intro r
    cases r <;> (unfold regionCounts; norm_num)

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC8675854.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (P6 vs Table 1): C_i * R_i = 3.60 * 1.67 = 6.012 != 6 = tau
    ((360 / 100 : ℝ) * (167 / 100) = 6012 / 1000 ∧
      (360 / 100 : ℝ) * (167 / 100) ≠ 6 ∧
      (6 : ℝ) / (167 / 100) < 360 / 100) ∧
    -- Erratum 2 (Eqs. 1, 6): Non-negativity violation for thalamus x_6 & even-power H(-x)=H(x)>0 artifact
    (let p := table1Params 2 2
     boxLower p 5 < 0 ∧
     bgctRHS p ![0, 0, 0, 3, 0, 0, 0] 5 < 0 ∧
     hill2 p.s (-1) = 1 / 5 ∧
     0 < p.T16 * hill2 p.s (-1)) ∧
    -- Erratum 3 (P29): Exactly 7 dynamical classes (not 8) partitioning all 12 regions
    ((∀ c : DynClass7, ∃ r : Region12, regionClass r = c) ∧
      (1 + 4 + 2 + 1 + 2 + 1 + 1 : ℕ) = 12 ∧ (7 : ℕ) ≠ 8) ∧
    -- Erratum 4 (P44 vs P2/P17): Low dopamine strictly lowers D1 (direct) & raises D2 (indirect) drive
    (let pHi := table1Params 2 2
     let pLo := { pHi with Dinput := 2 / 10 }
     ∀ x : Fin 7 → ℝ, bgctRHS pLo x 1 < bgctRHS pHi x 1 ∧ bgctRHS pHi x 2 < bgctRHS pLo x 2) := by
  refine ⟨by norm_num, ?_, ⟨?_, by norm_num, by norm_num⟩, ?_⟩
  · dsimp only
    simp only [table1Params, boxLower, bgctRHS, hill2, Matrix.cons_val]
    norm_num
  · intro c
    cases c
    · exact ⟨.I, rfl⟩
    · exact ⟨.II, rfl⟩
    · exact ⟨.IV, rfl⟩
    · exact ⟨.VI, rfl⟩
    · exact ⟨.IX, rfl⟩
    · exact ⟨.VII, rfl⟩
    · exact ⟨.XII, rfl⟩
  · dsimp only
    intro x
    unfold table1Params bgctRHS
    constructor <;> norm_num

end

end BioProblems.BasalGangliaCortexThalamusBifurcation
