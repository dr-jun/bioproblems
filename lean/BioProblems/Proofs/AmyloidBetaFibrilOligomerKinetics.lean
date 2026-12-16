import BioProblems.Statements.AmyloidBetaFibrilOligomerKinetics

/-!
# Verified Proofs: Mechanism of Fibril and Soluble Oligomer Formation in Amyloid Beta

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.AmyloidBetaFibrilOligomerKinetics` for Perez et al. (2019),
*J. Phys. Chem. B* 123(27):5678–5689 (`PMC6839771`).
-/

namespace BioProblems.Proofs.AmyloidBetaFibrilOligomerKinetics

open BioProblems.Statements.AmyloidBetaFibrilOligomerKinetics

private lemma nat_sub_cast_add {k m : ℕ} (hkm : k < m) :
    ((m - k : ℕ) : ℝ) + (k : ℝ) = (m : ℝ) := by
  have hle : k ≤ m := Nat.le_of_lt hkm
  exact_mod_cast Nat.sub_add_cancel hle

private lemma pow_mul_sub {x : ℝ} {k m : ℕ} (hkm : k < m) :
    x ^ (m - k) * x ^ k = x ^ m := by
  rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkm)]

private lemma dMass_pub_eq (p : Params) (hp : p.Valid) (s : State) :
    dMass_pub p s = p.a * s.x1 * s.y5 := by
  have hkm : p.k < p.m := hp.2.2.2.2.2.2.2.2.2.2.2.2
  have hcast : ((p.m - p.k : ℕ) : ℝ) = (p.m : ℝ) - (p.k : ℝ) := by
    have h := nat_sub_cast_add hkm
    linarith
  unfold dMass_pub dx1_pub dy5 dzk dzm df1
  rw [hcast]
  ring

theorem solution_published_mass_balance_erratum_and_repair :
    TargetPublishedMassBalanceErratumAndRepair := by
  intro p hp
  have ha : 0 < p.a := hp.2.2.1
  constructor
  · intro s
    have hpub : dMass_pub p s = p.a * s.x1 * s.y5 := dMass_pub_eq p hp s
    refine ⟨hpub, ?_, ?_⟩
    · have : dMass_corr p s = dMass_pub p s - p.a * s.x1 * s.y5 := by
        unfold dMass_corr dMass_pub dx1_corr; ring
      rw [this, hpub]; ring
    · intro hx1 hy5
      rw [hpub]
      positivity
  · intro st
    have hpub_eq : dMass_inh_pub p st = dMass_pub p st.base := by
      unfold dMass_inh_pub dMass_pub dx1_inh_pub; ring
    have hcorr_eq : dMass_inh_corr p st = dMass_corr p st.base := by
      unfold dMass_inh_corr dMass_corr dx1_inh_corr; ring
    have hpub : dMass_pub p st.base = p.a * st.base.x1 * st.base.y5 :=
      dMass_pub_eq p hp st.base
    have hcorr : dMass_corr p st.base = 0 := by
      have : dMass_corr p st.base = dMass_pub p st.base - p.a * st.base.x1 * st.base.y5 := by
        unfold dMass_corr dMass_pub dx1_corr; ring
      rw [this, hpub]; ring
    refine ⟨by rw [hpub_eq, hpub], by rw [hcorr_eq, hcorr], ?_⟩
    intro hx1 hy5
    rw [hpub_eq, hpub]
    positivity

theorem solution_off_pathway_quasi_equilibrium_and_buffering :
    TargetOffPathwayQuasiEquilibriumAndBuffering := by
  intro p hp
  have hα1 : 0 < p.alpha1 := hp.2.2.2.2.2.1
  have hα : 0 < p.alpha := hp.2.2.2.2.2.2.1
  have hβ : 0 < p.beta := hp.2.2.2.2.2.2.2.1
  have hβne : p.beta ≠ 0 := ne_of_gt hβ
  have hk1 : 1 ≤ p.k := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hkm : p.k < p.m := hp.2.2.2.2.2.2.2.2.2.2.2.2
  have hkpos : 0 < p.k := lt_of_lt_of_le Nat.zero_lt_one hk1
  have hmpos : 0 < p.m := lt_trans hkpos hkm
  constructor
  · intro s
    constructor
    · rintro ⟨hzk, hzm⟩
      unfold dzk at hzk
      unfold dzm at hzm
      have h1 : p.alpha1 * s.x1 ^ p.k - p.beta * s.zk = 0 := by linarith
      have hzk_eq : s.zk = (p.alpha1 / p.beta) * s.x1 ^ p.k := by
        field_simp [hβne]
        linarith
      have hzm_eq : s.zm = (p.alpha * p.alpha1 / p.beta ^ 2) * s.x1 ^ p.m := by
        have h2 : p.beta * s.zm = p.alpha * s.x1 ^ (p.m - p.k) * s.zk := by linarith
        rw [hzk_eq] at h2
        have hpow : s.x1 ^ (p.m - p.k) * s.x1 ^ p.k = s.x1 ^ p.m := pow_mul_sub hkm
        have h3 : p.beta ^ 2 * s.zm = p.alpha * p.alpha1 * s.x1 ^ p.m := by
          calc
            p.beta ^ 2 * s.zm = p.beta * (p.beta * s.zm) := by ring
            _ = p.beta * (p.alpha * s.x1 ^ (p.m - p.k) * ((p.alpha1 / p.beta) * s.x1 ^ p.k)) := by
              rw [h2]
            _ = p.alpha * p.alpha1 * (s.x1 ^ (p.m - p.k) * s.x1 ^ p.k) := by
              field_simp [hβne]
            _ = p.alpha * p.alpha1 * s.x1 ^ p.m := by rw [hpow]
        field_simp [hβne]
        linarith
      exact ⟨hzk_eq, hzm_eq⟩
    · rintro ⟨hzk_eq, hzm_eq⟩
      have hpow : s.x1 ^ (p.m - p.k) * s.x1 ^ p.k = s.x1 ^ p.m := pow_mul_sub hkm
      have hzm0 : dzm p s = 0 := by
        unfold dzm
        rw [hzk_eq, hzm_eq]
        have hmul :
            p.alpha * s.x1 ^ (p.m - p.k) * ((p.alpha1 / p.beta) * s.x1 ^ p.k) =
            (p.alpha * p.alpha1 / p.beta) * s.x1 ^ p.m := by
          calc
            p.alpha * s.x1 ^ (p.m - p.k) * ((p.alpha1 / p.beta) * s.x1 ^ p.k)
                = (p.alpha * p.alpha1 / p.beta) * (s.x1 ^ (p.m - p.k) * s.x1 ^ p.k) := by ring
            _ = (p.alpha * p.alpha1 / p.beta) * s.x1 ^ p.m := by rw [hpow]
        rw [hmul]
        field_simp [hβne]
        ring
      have hzk0 : dzk p s = 0 := by
        unfold dzk
        have h1 : p.alpha1 * s.x1 ^ p.k - p.beta * s.zk = 0 := by
          rw [hzk_eq]
          field_simp [hβne]
          ring
        unfold dzm at hzm0
        linarith
      exact ⟨hzk0, hzm0⟩
  · intro x1₁ x1₂ hx1 hlt
    unfold offPathwayBufferedMass
    have hpowk : x1₁ ^ p.k < x1₂ ^ p.k :=
      pow_lt_pow_left₀ hlt (le_of_lt hx1) (Nat.ne_of_gt hkpos)
    have hpowm : x1₁ ^ p.m < x1₂ ^ p.m :=
      pow_lt_pow_left₀ hlt (le_of_lt hx1) (Nat.ne_of_gt hmpos)
    have hck : 0 < (p.k : ℝ) * (p.alpha1 / p.beta) := by
      have hkR : (0 : ℝ) < (p.k : ℝ) := by exact_mod_cast hkpos
      positivity
    have hcm : 0 < (p.m : ℝ) * (p.alpha * p.alpha1 / p.beta ^ 2) := by
      have hmR : (0 : ℝ) < (p.m : ℝ) := by exact_mod_cast hmpos
      positivity
    have ht1 : (p.k : ℝ) * (p.alpha1 / p.beta) * x1₁ ^ p.k <
        (p.k : ℝ) * (p.alpha1 / p.beta) * x1₂ ^ p.k :=
      mul_lt_mul_of_pos_left hpowk hck
    have ht2 : (p.m : ℝ) * (p.alpha * p.alpha1 / p.beta ^ 2) * x1₁ ^ p.m <
        (p.m : ℝ) * (p.alpha * p.alpha1 / p.beta ^ 2) * x1₂ ^ p.m :=
      mul_lt_mul_of_pos_left hpowm hcm
    linarith

theorem solution_zabeta3_sequestration_and_elongation_threshold :
    TargetZAbeta3SequestrationAndElongationThreshold := by
  intro p hp
  have ha : 0 < p.a := hp.2.2.1
  have hζ : 0 < p.zeta := hp.2.2.2.2.2.2.2.2.1
  have hη : 0 < p.eta := hp.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hZT st hx1
    have hden : 0 < p.eta + p.zeta * st.base.x1 := by nlinarith
    have hden_ne : p.eta + p.zeta * st.base.x1 ≠ 0 := ne_of_gt hden
    have heq : dzab p st = 0 ↔ st.zab = p.eta * p.zabTotal / (p.eta + p.zeta * st.base.x1) := by
      unfold dzab
      constructor
      · intro h
        have hlin : (p.eta + p.zeta * st.base.x1) * st.zab = p.eta * p.zabTotal := by linarith
        field_simp [hden_ne]
        linarith
      · intro h
        rw [h]
        field_simp [hden_ne]
        ring
    refine ⟨heq, ?_⟩
    intro h0
    rw [heq.mp h0]
    constructor
    · positivity
    · rw [div_le_iff₀ hden]
      have hnonneg : 0 ≤ p.zabTotal * p.zeta * st.base.x1 := by positivity
      linarith
  · intro x1 hx1
    unfold zabBoundFraction
    have hden : 0 < p.eta + p.zeta * x1 := by nlinarith
    constructor
    · exact div_nonneg (by positivity) (le_of_lt hden)
    · rw [div_lt_one hden]
      linarith
  · intro x1₁ x1₂ hx1 hlt
    unfold zabBoundFraction
    have hd1 : 0 < p.eta + p.zeta * x1₁ := by nlinarith
    have hd2 : 0 < p.eta + p.zeta * x1₂ := by nlinarith
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdx : 0 < x1₂ - x1₁ := sub_pos.mpr hlt
    have hpos : 0 < p.eta * p.zeta * (x1₂ - x1₁) := by positivity
    linarith
  · intro s hf0
    have h1 : p.a * s.x1 * s.f0 - p.b * s.f0 = (p.a * s.x1 - p.b) * s.f0 := by ring
    rw [h1, mul_pos_iff_of_pos_right hf0]
    constructor
    · intro h
      rw [div_lt_iff₀ ha]
      linarith
    · intro h
      rw [div_lt_iff₀ ha] at h
      linarith
  · intro s hx1 hy5
    unfold df0
    positivity

end BioProblems.Proofs.AmyloidBetaFibrilOligomerKinetics
