import BioProblems.Statements.DrugResistantTBImmigrantMediaAudit

/-!
# Verified Proofs: Drug-Resistant TB Dynamics with Immigrants & Media Efficiency Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.DrugResistantTBImmigrantMediaAudit` for Mulugeta et al. (2025),
*Scientific Reports* 15:42419 (`PMC12660975`).
-/

namespace BioProblems.Proofs.DrugResistantTBImmigrantMediaAudit

open BioProblems.Statements.DrugResistantTBImmigrantMediaAudit

private lemma k_pos (P : TBParams) (h : P.Valid) :
    0 < k1 P ∧ 0 < k2 P ∧ 0 < k3 P := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hα, hδ, hγ, _, _, hθ, _, hμ, hd, hd1⟩
  unfold k1 k2 k3
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma basicR0_pos (P : TBParams) (h : P.Valid) : 0 < basicR0 P := by
  have ⟨hk1, hk2, hk3⟩ := k_pos P h
  rcases h with ⟨_, _, _, _, hβ, _, hm1, hω, hc0, _, hα, hδ, hγ, _, hp1, _, _, hμ, _, _⟩
  unfold basicR0
  have h1m : 0 < 1 - P.m := by linarith
  have h1p : 0 ≤ 1 - P.p := by linarith
  have hnum1 : 0 < P.alpha + P.c * (P.mu + P.delta) := by positivity
  have hnum2 : 0 < k3 P + (1 - P.p) * P.omega * P.gamma := by positivity
  positivity

private lemma cubic_pos_at_bound (a1 a2 a3 : ℝ) :
    let M : ℝ := 1 + |a1| + |a2| + |a3|
    0 < M ^ 3 + a1 * M ^ 2 + a2 * M + a3 := by
  dsimp only
  set M : ℝ := 1 + |a1| + |a2| + |a3|
  have hM_ge1 : 1 ≤ M := by
    have h1 := abs_nonneg a1; have h2 := abs_nonneg a2; have h3 := abs_nonneg a3
    linarith
  have hM2_ge1 : 1 ≤ M ^ 2 := by nlinarith
  have hM2_geM : M ≤ M ^ 2 := by nlinarith
  have h1 : -|a1| * M ^ 2 ≤ a1 * M ^ 2 := by
    have := neg_abs_le a1; nlinarith [sq_nonneg M]
  have h2 : -|a2| * M ≤ a2 * M := by
    have := neg_abs_le a2; nlinarith
  have h3 : -|a3| ≤ a3 := neg_abs_le a3
  have hs1 : |a2| * M ≤ |a2| * M ^ 2 := mul_le_mul_of_nonneg_left hM2_geM (abs_nonneg a2)
  have hs2 : |a3| ≤ |a3| * M ^ 2 := by nlinarith [abs_nonneg a3]
  have hsum : (|a1| + |a2| + |a3|) * M ^ 2 < M * M ^ 2 := by
    have hlt : |a1| + |a2| + |a3| < M := by dsimp only [M]; linarith
    have hpos : 0 < M ^ 2 := by linarith
    exact mul_lt_mul_of_pos_right hlt hpos
  have hpow : M * M ^ 2 = M ^ 3 := by ring
  linarith

/-- Proof of Target 1: Fatal DFEP non-existence erratum whenever `(1 - b) φ > 0` and exact
total-population invariant region bound `N ≤ (φ + Λ) / μ`. -/
theorem solution_dfep_nonexistence_erratum_and_invariant_region :
    TargetDFEPNonExistenceErratumAndInvariantRegion := by
  refine ⟨?_, ?_⟩
  · intro P hV
    rcases hV with ⟨hLam, hφ, hb0, hb1, _, _, _, _, _, _, _, _, _, _, _, _, _, hμ, _, _⟩
    dsimp only
    have hμ_ne : P.mu ≠ 0 := ne_of_gt hμ
    have hS0_pos : 0 < (P.b * P.phi + P.Lam) / P.mu := by positivity
    have hN0_ne : totalPop ((P.b * P.phi + P.Lam) / P.mu) 0 0 0 0 ≠ 0 := by
      unfold totalPop; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold rhsS; simp; field_simp [hμ_ne]; ring
    · unfold rhsL; simp
    · unfold rhsI; simp
    · unfold rhsID; ring
    · unfold rhsR; ring
    · unfold rhsI
      simp only [mul_zero, add_zero, zero_div, zero_add, sub_zero]
      rw [mul_eq_zero]
      constructor
      · rintro (h | h)
        · left; linarith
        · right; exact h
      · rintro (h | h)
        · left; linarith
        · right; exact h
    · intro hφ_pos hb_lt S R _
      unfold rhsI
      simp only [mul_zero, add_zero, zero_div, zero_add, sub_zero]
      have h1b : 0 < 1 - P.b := by linarith
      positivity
  · intro P S L I ID R hV _ _ hI hID _ hNpos
    rcases hV with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hμ, hd, hd1⟩
    have hNne : totalPop S L I ID R ≠ 0 := ne_of_gt hNpos
    have hsum : rhsS P S L I ID R + rhsL P S L I ID R + rhsI P S L I ID R +
        rhsID P I ID + rhsR P L I ID R =
        P.phi + P.Lam - P.mu * totalPop S L I ID R - P.d * I - P.d1 * ID := by
      unfold rhsS rhsL rhsI rhsID rhsR totalPop
      have hNne' : S + L + I + ID + R ≠ 0 := hNne
      field_simp [hNne']
      ring
    refine ⟨hsum, ?_⟩
    intro hNge
    rw [hsum]
    have h1 : P.phi + P.Lam ≤ P.mu * totalPop S L I ID R := by
      have := (div_le_iff₀ hμ).mp hNge
      linarith
    have h2 : 0 ≤ P.d * I := mul_nonneg hd hI
    have h3 : 0 ≤ P.d1 * ID := mul_nonneg hd1 hID
    linarith

/-- Proof of Target 2: Exact `R_0` positivity, rank-1 Next-Generation Matrix trace, media
efficacy derivative, normalized sensitivity index, and critical media threshold. -/
theorem solution_basic_r0_and_media_sensitivity :
    TargetBasicReproductionNumberAndMediaSensitivity := by
  intro P hV
  have ⟨hk1, hk2, hk3⟩ := k_pos P hV
  have hR0_pos : 0 < basicR0 P := basicR0_pos P hV
  rcases hV with ⟨_, _, _, _, hβ, hm0, hm1, hω, hc0, hc1, hα, hδ, hγ, hp0, hp1, hθ, _, hμ, hd, hd1⟩
  have h1m_pos : 0 < 1 - P.m := by linarith
  have h1m_ne : 1 - P.m ≠ 0 := ne_of_gt h1m_pos
  have hk1_ne : k1 P ≠ 0 := ne_of_gt hk1
  have hk2_ne : k2 P ≠ 0 := ne_of_gt hk2
  have hk3_ne : k3 P ≠ 0 := ne_of_gt hk3
  set C0 : ℝ := P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
    (k3 P + (1 - P.p) * P.omega * P.gamma) / (k2 P * k3 P * k1 P)
  have hC0_pos : 0 < C0 := by
    have h1p : 0 ≤ 1 - P.p := by linarith
    have hn1 : 0 < P.alpha + P.c * (P.mu + P.delta) := by positivity
    have hn2 : 0 < k3 P + (1 - P.p) * P.omega * P.gamma := by positivity
    positivity
  have hR0_lin : ∀ m : ℝ, R0OfMedia P m = (1 - m) * C0 := by
    intro m
    dsimp only [C0]
    unfold R0OfMedia basicR0 k1 k2 k3
    dsimp only
    ring
  have hderiv : HasDerivAt (R0OfMedia P) (-(R0OfMedia P P.m / (1 - P.m))) P.m := by
    have hfn : R0OfMedia P = fun m : ℝ => (1 - m) * C0 := funext hR0_lin
    rw [hfn]
    have hd1' : HasDerivAt (fun m : ℝ => 1 - m) (-1) P.m := by
      simpa using (hasDerivAt_id P.m).const_sub 1
    have hd2' := hd1'.mul_const C0
    have hEq : (-1 : ℝ) * C0 = -((1 - P.m) * C0 / (1 - P.m)) := by
      field_simp [h1m_ne]
    simpa only [hEq] using hd2'
  refine ⟨hR0_pos, ?_, hderiv, ?_, ?_, ?_⟩
  · -- Next-generation matrix trace equals R_0
    unfold basicR0 k1
    have hk1_ne' : P.mu + P.alpha + P.delta ≠ 0 := hk1_ne
    field_simp [hk1_ne', hk2_ne, hk3_ne]
    ring
  · -- Normalized forward sensitivity index Υ_m = -m / (1 - m)
    have hR0m_ne : R0OfMedia P P.m ≠ 0 := by
      have : R0OfMedia P P.m = basicR0 P := rfl
      rw [this]; exact ne_of_gt hR0_pos
    field_simp [h1m_ne, hR0m_ne]
  · -- Strict decrease in media efficacy m
    intro m1 m2 _ hm12 _
    rw [hR0_lin m1, hR0_lin m2]
    nlinarith
  · -- Critical media efficacy threshold m_c = 1 - 1 / R_0(0)
    intro hR00
    have hR00_eq : R0OfMedia P 0 = C0 := by rw [hR0_lin 0]; ring
    rw [hR00_eq] at hR00
    dsimp only
    rw [hR00_eq]
    have hmc0 : 0 < 1 - 1 / C0 := by
      have : 1 / C0 < 1 := (div_lt_one hC0_pos).mpr hR00
      linarith
    have hmc1 : 1 - 1 / C0 < 1 := by
      have : 0 < 1 / C0 := one_div_pos.mpr hC0_pos
      linarith
    refine ⟨hmc0, hmc1, ?_⟩
    intro m _ _
    rw [hR0_lin m]
    constructor
    · intro hlt
      have h1 : 1 - m < 1 / C0 := (lt_div_iff₀ hC0_pos).mpr (by linarith)
      linarith
    · intro hgt
      have h1 : 1 - m < 1 / C0 := by linarith
      have h2 := (lt_div_iff₀ hC0_pos).mp h1
      linarith

/-- Proof of Target 3: Corrected Theorem 3.3 (Routh-Hurwitz local asymptotic stability for
`R_0 < 1` and unstable positive real eigenvalue for `R_0 > 1`). -/
theorem solution_corrected_theorem33_routh_hurwitz :
    TargetCorrectedTheorem33RouthHurwitz := by
  intro P hV
  have ⟨hk1, hk2, hk3⟩ := k_pos P hV
  rcases hV with ⟨_, _, _, _, hβ, _, hm1, hω, hc0, hc1, hα, hδ, hγ, _, hp1, _, _, hμ, _, _⟩
  have hk1_ne : k1 P ≠ 0 := ne_of_gt hk1
  have hk2_ne : k2 P ≠ 0 := ne_of_gt hk2
  have hk3_ne : k3 P ≠ 0 := ne_of_gt hk3
  have ha3_eq : charA3 P = k1 P * k2 P * k3 P * (1 - basicR0 P) := by
    unfold charA3 basicR0 k1
    have hk1_ne' : P.mu + P.alpha + P.delta ≠ 0 := hk1_ne
    field_simp [hk1_ne', hk2_ne, hk3_ne]
    ring
  refine ⟨ha3_eq, ?_, ?_⟩
  · -- R_0 < 1 implies all 4 Routh-Hurwitz inequalities hold strictly
    intro hR0_lt
    have ha3_pos : 0 < charA3 P := by
      rw [ha3_eq]
      have h1r : 0 < 1 - basicR0 P := by linarith
      positivity
    set C1 : ℝ := (1 - P.c) * (1 - P.m) * P.beta
    set C2 : ℝ := P.c * (1 - P.m) * P.beta
    set g1 : ℝ := (1 - P.p) * P.gamma
    have h1m : 0 < 1 - P.m := by linarith
    have h1c : 0 ≤ 1 - P.c := by linarith
    have h1p : 0 ≤ 1 - P.p := by linarith
    have hC1_nn : 0 ≤ C1 := by positivity
    have hC2_nn : 0 ≤ C2 := by positivity
    have hg1_nn : 0 ≤ g1 := by positivity
    -- Step 1: Show D2 := k2 - C2 > 0 (since C2 <= R0 * k2 < k2)
    have hD2_pos : 0 < k2 P - C2 := by
      have hck1 : P.c * k1 P ≤ P.alpha + P.c * (P.mu + P.delta) := by
        unfold k1; nlinarith
      have hC2_le : C2 ≤ basicR0 P * k2 P := by
        unfold basicR0
        have hnum_le : P.c * k1 P * k3 P ≤
            (P.alpha + P.c * (P.mu + P.delta)) * (k3 P + (1 - P.p) * P.omega * P.gamma) := by
          have h3 : k3 P ≤ k3 P + (1 - P.p) * P.omega * P.gamma := by
            have : 0 ≤ (1 - P.p) * P.omega * P.gamma := by positivity
            linarith
          have hnn : 0 ≤ P.c * k1 P := by positivity
          have hnn2 : 0 ≤ P.alpha + P.c * (P.mu + P.delta) := by positivity
          nlinarith
        have hstep : C2 * (k1 P * k3 P) ≤
            (1 - P.m) * P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
              (k3 P + (1 - P.p) * P.omega * P.gamma) := by
          have : C2 * (k1 P * k3 P) = (1 - P.m) * P.beta * (P.c * k1 P * k3 P) := by
            dsimp only [C2]; ring
          rw [this]
          have hpos : 0 < (1 - P.m) * P.beta := by positivity
          nlinarith
        have hdiv : C2 ≤ (1 - P.m) * P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
            (k3 P + (1 - P.p) * P.omega * P.gamma) / (k1 P * k3 P) :=
          (le_div_iff₀ (mul_pos hk1 hk3)).mpr hstep
        have hEq : (1 - P.m) * P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
            (k3 P + (1 - P.p) * P.omega * P.gamma) / (k1 P * k3 P) =
            (1 - P.m) * P.beta * (P.alpha + P.c * (P.mu + P.delta)) *
              (k3 P + (1 - P.p) * P.omega * P.gamma) / (k2 P * k3 P * k1 P) * k2 P := by
          field_simp [hk1_ne, hk2_ne, hk3_ne]
        linarith
      nlinarith
    set D2 : ℝ := k2 P - C2
    -- Step 2: Show X := k1 * D2 - α * C1 > 0 and Y := k3 * D2 - g1 * ω * C2 > 0 from a_3 > 0
    have ha3_expand : charA3 P =
        k1 P * k3 P * D2 - P.alpha * k3 P * C1 - g1 * P.omega * (k1 P * C2 + P.alpha * C1) := by
      unfold charA3; dsimp only [C1, C2, g1, D2]; ring
    have hX_pos : 0 < k1 P * D2 - P.alpha * C1 := by
      have h1 : k3 P * (k1 P * D2 - P.alpha * C1) =
          charA3 P + g1 * P.omega * (k1 P * C2 + P.alpha * C1) := by
        rw [ha3_expand]; ring
      have hpos : 0 < k3 P * (k1 P * D2 - P.alpha * C1) := by
        rw [h1]
        have hnn : 0 ≤ g1 * P.omega * (k1 P * C2 + P.alpha * C1) := by positivity
        linarith
      exact pos_of_mul_pos_right hpos (le_of_lt hk3)
    have hY_pos : 0 < k3 P * D2 - g1 * P.omega * C2 := by
      have h1 : k1 P * (k3 P * D2 - g1 * P.omega * C2) =
          charA3 P + P.alpha * C1 * (k3 P + g1 * P.omega) := by
        rw [ha3_expand]; ring
      have hpos : 0 < k1 P * (k3 P * D2 - g1 * P.omega * C2) := by
        rw [h1]
        have hnn : 0 ≤ P.alpha * C1 * (k3 P + g1 * P.omega) := by positivity
        linarith
      exact pos_of_mul_pos_right hpos (le_of_lt hk1)
    set X : ℝ := k1 P * D2 - P.alpha * C1
    set Y : ℝ := k3 P * D2 - g1 * P.omega * C2
    have ha1_pos : 0 < charA1 P := by
      have : charA1 P = k1 P + k3 P + D2 := rfl
      linarith
    have ha2_pos : 0 < charA2 P := by
      have : charA2 P = k1 P * k3 P + X + Y := by
        unfold charA2; dsimp only [C1, C2, g1, D2, X, Y]; ring
      rw [this]
      positivity
    have hrh_pos : charA3 P < charA1 P * charA2 P := by
      have hid : charA1 P * charA2 P - charA3 P =
          (k1 P + k3 P) * (k1 P * k3 P) + 2 * k1 P * k3 P * D2 +
          (k1 P + D2) * X + (k3 P + D2) * Y + g1 * P.omega * P.alpha * C1 := by
        unfold charA1 charA2 charA3
        dsimp only [C1, C2, g1, D2, X, Y]
        ring
      have hpos : 0 < charA1 P * charA2 P - charA3 P := by
        rw [hid]
        positivity
      linarith
    exact ⟨ha1_pos, ha2_pos, ha3_pos, hrh_pos⟩
  · -- R_0 > 1 implies a_3 < 0 and existence of a strictly positive real eigenvalue λ* > 0
    intro hR0_gt
    have ha3_neg : charA3 P < 0 := by
      rw [ha3_eq]
      have h1r : 1 - basicR0 P < 0 := by linarith
      have hk : 0 < k1 P * k2 P * k3 P := by positivity
      exact mul_neg_of_pos_of_neg hk h1r
    refine ⟨ha3_neg, ?_⟩
    set M : ℝ := 1 + |charA1 P| + |charA2 P| + |charA3 P|
    have hM_ge1 : 1 ≤ M := by
      have h1 : 0 ≤ |charA1 P| := abs_nonneg _
      have h2 : 0 ≤ |charA2 P| := abs_nonneg _
      have h3 : 0 ≤ |charA3 P| := abs_nonneg _
      linarith
    have hM_pos : 0 < M := by linarith
    have hP0 : infectedCharPoly P 0 = charA3 P := by unfold infectedCharPoly; ring
    have hPM_pos : 0 < infectedCharPoly P M := by
      unfold infectedCharPoly
      exact cubic_pos_at_bound (charA1 P) (charA2 P) (charA3 P)
    have hcont : Continuous (infectedCharPoly P) := by
      unfold infectedCharPoly
      continuity
    have hmem : (0 : ℝ) ∈ Set.Icc (infectedCharPoly P 0) (infectedCharPoly P M) := by
      rw [hP0]
      exact ⟨le_of_lt ha3_neg, le_of_lt hPM_pos⟩
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc (le_of_lt hM_pos) hcont.continuousOn hmem
    have hlam_pos : 0 < lam := by
      rcases eq_or_lt_of_le hlam_mem.1 with h0 | hpos
      · rw [← h0, hP0] at hlam_eq; linarith
      · exact hpos
    exact ⟨lam, hlam_pos, hlam_eq⟩

end BioProblems.Proofs.DrugResistantTBImmigrantMediaAudit
