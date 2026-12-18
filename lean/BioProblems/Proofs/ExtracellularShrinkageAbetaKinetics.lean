import BioProblems.Statements.ExtracellularShrinkageAbetaKinetics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Shrinking of Extracellular Space During Metabolic Stress Accelerates Amyloid-Beta Aggregation

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites formalizing and
auditing De Oliveira, Karunarathne, Zona, Muschol & Ullah (2026), *Biomolecules* 16(7):1053,
PMC13406372, PMID:42509845, DOI:10.3390/biom16071053:

1. `solution_abeta_stoichiometry_conservation_and_erratum`
2. `solution_volume_shrinkage_amplification_and_secondary_nucleation`
3. `solution_hh_gating_singularities_and_membrane_bounds`
4. `solution_nernst_chloride_erratum_and_resting_potential_shift`
5. `solution_ion_charge_conservation_and_nkcc1_erratum`
6. `solution_osmotic_volume_erratum_and_tortuosity_feedback`
7. `solution_hypoxia_pump_and_unique_oxygen_equilibrium`
-/

namespace BioProblems.ExtracellularShrinkageAbetaKinetics

noncomputable section

open Filter Topology

/-! ### Helper lemmas for Suite 1: Abeta42 stoichiometry & mass balance (Eq. 1) -/

private lemma mass_rate_pub_eq (p : AbetaParams) (k2 Vol_o : ℝ) (s : AbetaCounts) :
    dNX1Pub p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
      (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s =
    (p.a * conc s.NX1 Vol_o * conc s.NYn Vol_o -
      (p.k : ℝ) * (p.beta1 - p.beta) * conc s.NZk Vol_o) * Vol_o := by
  have hmk : ((p.m - p.k : ℕ) : ℝ) = (p.m : ℝ) - (p.k : ℝ) := Nat.cast_sub p.hkm.le
  unfold dNX1Pub dNYn dNZk dNZm dNF1
  rw [hmk]
  ring

private lemma mass_rate_rep_eq_zero (p : AbetaParams) (k2 Vol_o : ℝ) (s : AbetaCounts) :
    dNX1Rep p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
      (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s = 0 := by
  have hmk : ((p.m - p.k : ℕ) : ℝ) = (p.m : ℝ) - (p.k : ℝ) := Nat.cast_sub p.hkm.le
  unfold dNX1Rep dNYn dNZk dNZm dNF1
  rw [hmk]
  ring

/-! ### Suite 1: Abeta42 stoichiometry conservation, Errata 1-2 & fibril irreversibility -/

/-- **Theorem Suite 1 (Eq. 1 Stoichiometry Conservation, Published Errata 1-2 & Fibril Positivity)**:
    Audits published Eq. (1) (raw XML `FD1`) and Table 1 against mass conservation and
    nonnegativity:
    (1) **Published Erratum 1 (dual mass-conservation violation in `d(N X_1)/dt`)**: exact
        mass-rate defect `(a [X_1][Y_n] - k (beta_1 - beta) [Z_k]) Vol_o`, proving strict
        phantom monomer creation on active fibril conversion (`NZk = 0`) and strict mass
        leakage on dimer dissociation (`NYn = 0, beta_1 > beta`, with Table 1's exact
        `beta_1 - beta = (99/100) beta_1`, a 99% mass loss);
    (2) **Repaired exact mass conservation**: restoring `-a [X_1][Y_n]` and `+k beta_1 [Z_k]`
        conserves `N_{X1} + n N_{Yn} + k N_{Zk} + m N_{Zm} + N_{F^(1)}` identically for all
        dynamic volumes `Vol_o > 0` and all `(n, k, m)`;
    (3) **Published Erratum 2 (fibril mass nonnegativity breakdown & Table 1 `b/a = 100 uM`)**:
        for `b > 0`, `[F^(0)] > 0`, `NYn = 0`, and `[X_1] < b/a`, `d(N F^(1))/dt < 0` even at
        `N_{F^(1)} = 0` (and Table 1 gives `b/a = 1e-4 M = 100 uM > 50 uM`);
    (4) **Irreversible fibril repair (`b = 0`, Fig. 1A)**: `d(N F^(0))/dt >= 0`,
        `d(N F^(1))/dt >= 0`, minimum-length excess `d(N_{F^(1)} - (n+1) N_{F^(0)})/dt >= 0`,
        and exact post-saturation stasis (`dNF0 = dNF1 = 0` when `NX1 = NYn = 0` for any `Vol_o`). -/
theorem solution_abeta_stoichiometry_conservation_and_erratum
    (p : AbetaParams) (k2 Vol_o : ℝ) (hV : 0 < Vol_o) :
    (∀ s : AbetaCounts,
      dNX1Pub p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
        (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s =
      (p.a * conc s.NX1 Vol_o * conc s.NYn Vol_o -
        (p.k : ℝ) * (p.beta1 - p.beta) * conc s.NZk Vol_o) * Vol_o) ∧
    (∀ s : AbetaCounts, 0 < s.NX1 → 0 < s.NYn → s.NZk = 0 →
      0 < dNX1Pub p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
        (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s) ∧
    (∀ s : AbetaCounts, p.beta < p.beta1 → s.NYn = 0 → 0 < s.NZk →
      dNX1Pub p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
        (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s < 0) ∧
    (witnessAbeta.beta1 - witnessAbeta.beta = (99 / 100 : ℝ) * witnessAbeta.beta1) ∧
    (∀ s : AbetaCounts,
      dNX1Rep p k2 Vol_o s + (p.n : ℝ) * dNYn p k2 Vol_o s + (p.k : ℝ) * dNZk p Vol_o s +
        (p.m : ℝ) * dNZm p Vol_o s + dNF1 p Vol_o s = 0) ∧
    (∀ s : AbetaCounts, 0 < p.b → s.NYn = 0 → 0 < s.NF0 → s.NF1 = 0 →
      conc s.NX1 Vol_o < p.b / p.a → dNF1 p Vol_o s < 0) ∧
    (witnessAbeta.b / witnessAbeta.a = (10 : ℝ) ^ (-4 : ℤ) ∧
      (50 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) < witnessAbeta.b / witnessAbeta.a) ∧
    (∀ s : AbetaCounts, p.b = 0 → 0 ≤ s.NX1 → 0 ≤ s.NYn → 0 ≤ s.NF0 →
      0 ≤ dNF0 p Vol_o s ∧ 0 ≤ dNF1 p Vol_o s ∧
      0 ≤ dNF1 p Vol_o s - ((p.n : ℝ) + 1) * dNF0 p Vol_o s) ∧
    (∀ s : AbetaCounts, p.b = 0 → s.NX1 = 0 → s.NYn = 0 →
      dNF0 p Vol_o s = 0 ∧ dNF1 p Vol_o s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact mass_rate_pub_eq p k2 Vol_o s
  · intro s hX hY hZ
    rw [mass_rate_pub_eq]
    simp only [conc, hZ, zero_div, mul_zero, sub_zero]
    have ha := p.ha
    positivity
  · intro s hbb hY hZ
    rw [mass_rate_pub_eq]
    simp only [conc, hY, zero_div, mul_zero, zero_sub]
    have hk_pos : (0 : ℝ) < (p.k : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one p.hk)
    have hdiff : 0 < p.beta1 - p.beta := sub_pos.mpr hbb
    have hpos : 0 < (p.k : ℝ) * (p.beta1 - p.beta) * (s.NZk / Vol_o) * Vol_o := by positivity
    linarith
  · unfold witnessAbeta; norm_num
  · intro s; exact mass_rate_rep_eq_zero p k2 Vol_o s
  · intro s _hb hY hF0 _hF1 hXlt
    unfold dNF1
    have hY0 : conc s.NYn Vol_o = 0 := by simp [conc, hY]
    rw [hY0]
    have hax : p.a * conc s.NX1 Vol_o < p.b := (lt_div_iff₀' p.ha).mp hXlt
    have hF0c : 0 < conc s.NF0 Vol_o := div_pos hF0 hV
    have hneg : p.a * conc s.NX1 Vol_o * conc s.NF0 Vol_o - p.b * conc s.NF0 Vol_o < 0 := by
      nlinarith
    have : (((p.n : ℝ) + 1) * p.a * conc s.NX1 Vol_o * 0 +
        p.a * conc s.NX1 Vol_o * conc s.NF0 Vol_o - p.b * conc s.NF0 Vol_o) * Vol_o =
      (p.a * conc s.NX1 Vol_o * conc s.NF0 Vol_o - p.b * conc s.NF0 Vol_o) * Vol_o := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hneg hV
  · constructor
    · unfold witnessAbeta; norm_num
    · unfold witnessAbeta; norm_num
  · intro s hb0 hX hY hF0
    have hXc : 0 ≤ conc s.NX1 Vol_o := div_nonneg hX hV.le
    have hYc : 0 ≤ conc s.NYn Vol_o := div_nonneg hY hV.le
    have hF0c : 0 ≤ conc s.NF0 Vol_o := div_nonneg hF0 hV.le
    have ha := p.ha.le
    refine ⟨?_, ?_, ?_⟩
    · unfold dNF0; positivity
    · unfold dNF1; rw [hb0]; simp only [zero_mul, sub_zero]; positivity
    · have hsub : dNF1 p Vol_o s - ((p.n : ℝ) + 1) * dNF0 p Vol_o s =
          (p.a * conc s.NX1 Vol_o * conc s.NF0 Vol_o) * Vol_o := by
        unfold dNF1 dNF0; rw [hb0]; ring
      rw [hsub]; positivity
  · intro s hb0 hX hY
    unfold dNF0 dNF1
    simp [conc, hb0, hX, hY]

/-! ### Helper lemmas for Suite 2: Volume-scaling laws & Eq. (2) secondary nucleation -/

private lemma hasDerivAt_x5_exp (r x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ 5 * Real.exp (-r * t))
      (x ^ 4 * (5 - r * x) * Real.exp (-r * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 5) (5 * x ^ 4) x := by
    simpa using (hasDerivAt_pow 5 x)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (Real.exp (-r * x) * (-r)) x := by
    have hl : HasDerivAt (fun t : ℝ => -r * t) (-r) x := by
      simpa using (hasDerivAt_id x).const_mul (-r)
    exact hl.exp
  have hm : HasDerivAt (fun t : ℝ => t ^ 5 * Real.exp (-r * t))
      (5 * x ^ 4 * Real.exp (-r * x) + x ^ 5 * (Real.exp (-r * x) * (-r))) x := h1.mul h2
  convert hm using 1
  ring

private lemma hasDerivAt_effectiveSecondaryNuc (x : ℝ) :
    HasDerivAt effectiveSecondaryNuc
      (x ^ 4 * ((3082 / 1000000000000 : ℝ) * (5 - (21 / 80 : ℝ) * x) *
          Real.exp (-(21 / 80 : ℝ) * x) +
        (15239 / 100000000000 : ℝ) * (5 - (73 / 100 : ℝ) * x) *
          Real.exp (-(73 / 100 : ℝ) * x))) x := by
  have h1 : HasDerivAt (fun t : ℝ => (3082 / 1000000000000 : ℝ) * (t ^ 5 * Real.exp (-(21 / 80 : ℝ) * t)))
      ((3082 / 1000000000000 : ℝ) * (x ^ 4 * (5 - (21 / 80 : ℝ) * x) * Real.exp (-(21 / 80 : ℝ) * x))) x :=
    (hasDerivAt_x5_exp (21 / 80 : ℝ) x).const_mul (3082 / 1000000000000 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => (15239 / 100000000000 : ℝ) * (t ^ 5 * Real.exp (-(73 / 100 : ℝ) * t)))
      ((15239 / 100000000000 : ℝ) * (x ^ 4 * (5 - (73 / 100 : ℝ) * x) * Real.exp (-(73 / 100 : ℝ) * x))) x :=
    (hasDerivAt_x5_exp (73 / 100 : ℝ) x).const_mul (15239 / 100000000000 : ℝ)
  have hsum : HasDerivAt (fun t : ℝ =>
      (3082 / 1000000000000 : ℝ) * (t ^ 5 * Real.exp (-(21 / 80 : ℝ) * t)) +
      (15239 / 100000000000 : ℝ) * (t ^ 5 * Real.exp (-(73 / 100 : ℝ) * t)))
      ((3082 / 1000000000000 : ℝ) * (x ^ 4 * (5 - (21 / 80 : ℝ) * x) * Real.exp (-(21 / 80 : ℝ) * x)) +
       (15239 / 100000000000 : ℝ) * (x ^ 4 * (5 - (73 / 100 : ℝ) * x) * Real.exp (-(73 / 100 : ℝ) * x))) x :=
    h1.add h2
  have heq : effectiveSecondaryNuc = fun t : ℝ =>
      (3082 / 1000000000000 : ℝ) * (t ^ 5 * Real.exp (-(21 / 80 : ℝ) * t)) +
      (15239 / 100000000000 : ℝ) * (t ^ 5 * Real.exp (-(73 / 100 : ℝ) * t)) := by
    funext t; unfold effectiveSecondaryNuc k2Secondary; ring
  rw [heq]
  convert hsum using 1
  ring

/-! ### Suite 2: Volume-shrinkage amplification, off-pathway switch & Eq. (2) competition -/

/-- **Theorem Suite 2 (ECS Shrinkage Molecularity Amplification, Off-Pathway Switch & Eq. 2)**:
    Formalizes the central biophysical mechanism of PMC13406372:
    (1) **Exact molecularity scaling**: shrinking `Vol_o = Vol_o0 / lam` (`lam > 0`) leaves all
        unimolecular dissociation counts volume-invariant (`lam^0 = 1`), amplifies bimolecular
        dimerization/conversion/elongation by `lam`, primary nucleation by `lam^(n - 1)`
        (`lam^4`), and off-pathway globular oligomerization by `lam^(m - k)` (`lam^8`);
    (2) **Strict selectivity hierarchy**: for `lam > 1` and `n = 5, k = 2, m = 10` (general
        `1 < k`, `k - 1 < n - 1 < m - k < m - 1`), `1 < lam < lam^4 < lam^8 < lam^9`, so ECS
        shrinkage selectively amplifies gO formation over primary nucleation (`lam^4`) and over
        dimer formation (`lam^7`);
    (3) **Off-pathway two-step equilibrium & Table 1 subcritical-to-supercritical switch**:
        proves exact equilibrium counts `eqNZk, eqNZm` solving `dNZk = dNZm = 0`, exact
        `lam^(m - 1)` (`lam^9`) oligomer-to-monomer ratio amplification, Table 1's exact
        `K_gO = 5e53 M^-9`, and at baseline `0.5 uM`, `10 K_gO x_0^9 < 1/100` (subcritical)
        while `3.5x` ECS compression yields `10 K_gO (3.5 x_0)^9 > 700` (supercritical);
    (4) **Eq. (2) biphasic secondary nucleation `k_2(x)` and non-monotonic `g(x) = x^5 k_2(x)`**:
        `k_2(x) > 0` is strictly decreasing on `ℝ`, while `g(x) = x^5 k_2(x)` is strictly
        increasing on `(0, 500/73)` (`< 6.85 uM`, ECS shrinkage accelerates secondary nucleation)
        and strictly decreasing on `(400/21, +inf)` (`> 19.05 uM`, oligomer lateral-surface
        blocking overwhelms 5th-order mass action). -/
theorem solution_volume_shrinkage_amplification_and_secondary_nucleation
    (p : AbetaParams) (Vol_o0 lam : ℝ) (hV0 : 0 < Vol_o0) (hlam : 0 < lam) :
    let Vol_o := Vol_o0 / lam
    (∀ rate NS : ℝ, fluxUnimolDissoc rate Vol_o NS = fluxUnimolDissoc rate Vol_o0 NS) ∧
    (∀ NX1 : ℝ, fluxDimerForm p Vol_o NX1 = lam ^ (p.k - 1) * fluxDimerForm p Vol_o0 NX1) ∧
    (∀ NX1 NYn : ℝ, fluxFibrilConv p Vol_o NX1 NYn = lam * fluxFibrilConv p Vol_o0 NX1 NYn) ∧
    (∀ NX1 NF0 : ℝ, fluxFibrilElong p Vol_o NX1 NF0 = lam * fluxFibrilElong p Vol_o0 NX1 NF0) ∧
    (∀ NX1 : ℝ, fluxPrimaryNuc p Vol_o NX1 = lam ^ (p.n - 1) * fluxPrimaryNuc p Vol_o0 NX1) ∧
    (∀ NX1 NZk : ℝ, fluxOligoForm p Vol_o NX1 NZk =
      lam ^ (p.m - p.k) * fluxOligoForm p Vol_o0 NX1 NZk) ∧
    (1 < lam → p.k = 2 → p.n = 5 → p.m = 10 →
      1 < lam ^ (p.k - 1) ∧ lam ^ (p.k - 1) < lam ^ (p.n - 1) ∧
      lam ^ (p.n - 1) < lam ^ (p.m - p.k) ∧ lam ^ (p.m - p.k) < lam ^ (p.m - 1)) ∧
    (∀ NX1 NYn NF0 NF1 : ℝ,
      let sEq : AbetaCounts := ⟨NX1, NYn, eqNZk p Vol_o NX1, eqNZm p Vol_o NX1, NF0, NF1⟩
      dNZk p Vol_o sEq = 0 ∧ dNZm p Vol_o sEq = 0 ∧
      eqNZm p Vol_o NX1 = lam ^ (p.m - 1) * eqNZm p Vol_o0 NX1) ∧
    (offPathwayEquilConst witnessAbeta = 5 * (10 : ℝ) ^ (53 : ℤ) ∧
      10 * offPathwayEquilConst witnessAbeta * ((5 : ℝ) * (10 : ℝ) ^ (-7 : ℤ)) ^ 9 < 1 / 100 ∧
      700 < 10 * offPathwayEquilConst witnessAbeta *
        ((7 / 2 : ℝ) * ((5 : ℝ) * (10 : ℝ) ^ (-7 : ℤ))) ^ 9) ∧
    ((∀ x : ℝ, 0 < k2Secondary x) ∧ StrictAnti k2Secondary ∧
      StrictMonoOn effectiveSecondaryNuc (Set.Ioo 0 (500 / 73 : ℝ)) ∧
      StrictAntiOn effectiveSecondaryNuc (Set.Ioi (400 / 21 : ℝ))) := by
  intro Vol_o
  have hVo : 0 < Vol_o := div_pos hV0 hlam
  have hV0ne : Vol_o0 ≠ 0 := hV0.ne'
  have hlamne : lam ≠ 0 := hlam.ne'
  have hVone : Vol_o ≠ 0 := hVo.ne'
  have hconc_scale : ∀ N : ℝ, conc N Vol_o = lam * conc N Vol_o0 := by
    intro N; simp only [conc, Vol_o]; field_simp [hV0ne, hlamne]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rate NS
    unfold fluxUnimolDissoc conc
    field_simp [hVone, hV0ne]
  · intro NX1
    unfold fluxDimerForm
    rw [hconc_scale NX1, mul_pow]
    have hpow : lam ^ p.k = lam ^ (p.k - 1) * lam := by
      conv_lhs => rw [← Nat.sub_add_cancel p.hk, pow_succ]
    rw [hpow]
    dsimp only [Vol_o]
    field_simp [hlamne]
  · intro NX1 NYn
    unfold fluxFibrilConv
    rw [hconc_scale NX1, hconc_scale NYn]
    dsimp only [Vol_o]
    field_simp [hlamne]
  · intro NX1 NF0
    unfold fluxFibrilElong
    rw [hconc_scale NX1, hconc_scale NF0]
    dsimp only [Vol_o]
    field_simp [hlamne]
  · intro NX1
    unfold fluxPrimaryNuc
    rw [hconc_scale NX1, mul_pow]
    have hpow : lam ^ p.n = lam ^ (p.n - 1) * lam := by
      conv_lhs => rw [← Nat.sub_add_cancel p.hn, pow_succ]
    rw [hpow]
    dsimp only [Vol_o]
    field_simp [hlamne]
  · intro NX1 NZk
    unfold fluxOligoForm
    rw [hconc_scale NX1, hconc_scale NZk, mul_pow]
    dsimp only [Vol_o]
    field_simp [hlamne]
  · intro hlam1 hk2 hn5 hm10
    rw [hk2, hn5, hm10]
    norm_num
    refine ⟨hlam1, ?_, ?_, ?_⟩
    · exact pow_lt_pow_right₀ hlam1 (by omega : 1 < 4) |> fun h => by simpa using h
    · exact pow_lt_pow_right₀ hlam1 (by omega : 4 < 8)
    · exact pow_lt_pow_right₀ hlam1 (by omega : 8 < 9)
  · intro NX1 NYn NF0 NF1
    dsimp only
    have hbe1 : p.beta1 ≠ 0 := p.hbeta1.ne'
    have hbe : p.beta ≠ 0 := p.hbeta.ne'
    have hVok : Vol_o ^ p.k = Vol_o ^ (p.k - 1) * Vol_o := by
      conv_lhs => rw [← Nat.sub_add_cancel p.hk, pow_succ]
    have hVom : Vol_o ^ p.m = Vol_o ^ (p.m - 1) * Vol_o := by
      have hm1 : 1 ≤ p.m := le_trans p.hk p.hkm.le
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ]
    have hpow_mk : (p.m - p.k) + p.k = p.m := Nat.sub_add_cancel p.hkm.le
    have hpow_mk_sub : (p.m - p.k) + (p.k - 1) = p.m - 1 := by
      have hk := p.hk; have hkm := p.hkm; omega
    have hZk_eq : p.alpha1 * (conc NX1 Vol_o) ^ p.k - p.beta1 * conc (eqNZk p Vol_o NX1) Vol_o = 0 := by
      unfold eqNZk conc
      rw [div_pow, hVok]
      field_simp [hbe1, hVone, pow_ne_zero (p.k - 1) hVone]
      ring
    have hZm_eq : p.alpha * (conc NX1 Vol_o) ^ (p.m - p.k) * conc (eqNZk p Vol_o NX1) Vol_o -
        p.beta * conc (eqNZm p Vol_o NX1) Vol_o = 0 := by
      unfold eqNZk eqNZm offPathwayEquilConst conc
      rw [div_pow]
      have hNX : NX1 ^ (p.m - p.k) * NX1 ^ p.k = NX1 ^ p.m := by
        rw [← pow_add, hpow_mk]
      have hVo_mul : Vol_o ^ (p.m - p.k) * Vol_o ^ (p.k - 1) = Vol_o ^ (p.m - 1) := by
        rw [← pow_add, hpow_mk_sub]
      have h1 : p.alpha * (NX1 ^ (p.m - p.k) / Vol_o ^ (p.m - p.k)) *
          (p.alpha1 / p.beta1 * NX1 ^ p.k / Vol_o ^ (p.k - 1) / Vol_o) =
          (p.alpha * p.alpha1 * (NX1 ^ (p.m - p.k) * NX1 ^ p.k)) /
            (p.beta1 * (Vol_o ^ (p.m - p.k) * Vol_o ^ (p.k - 1)) * Vol_o) := by
        field_simp [hbe1, hVone, pow_ne_zero (p.m - p.k) hVone, pow_ne_zero (p.k - 1) hVone]
      rw [h1, hNX, hVo_mul]
      field_simp [hbe1, hbe, hVone, pow_ne_zero (p.m - 1) hVone]
      ring
    refine ⟨?_, ?_, ?_⟩
    · unfold dNZk; dsimp only; rw [hZk_eq, hZm_eq]; ring
    · unfold dNZm; dsimp only; rw [hZm_eq]; ring
    · unfold eqNZm
      dsimp only [Vol_o]
      rw [div_pow]
      field_simp [pow_ne_zero (p.m - 1) hV0ne, pow_ne_zero (p.m - 1) hlamne]
  · refine ⟨?_, ?_, ?_⟩
    · unfold offPathwayEquilConst witnessAbeta; norm_num
    · unfold offPathwayEquilConst witnessAbeta; norm_num
    · unfold offPathwayEquilConst witnessAbeta; norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro x; unfold k2Secondary; positivity
    · intro x y hxy
      unfold k2Secondary
      have h1 : Real.exp (-(21 / 80 : ℝ) * y) < Real.exp (-(21 / 80 : ℝ) * x) :=
        Real.exp_lt_exp.mpr (by linarith)
      have h2 : Real.exp (-(73 / 100 : ℝ) * y) < Real.exp (-(73 / 100 : ℝ) * x) :=
        Real.exp_lt_exp.mpr (by linarith)
      nlinarith
    · apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (500 / 73 : ℝ))
      · exact (continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_effectiveSecondaryNuc x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Ioo] at hx
        rw [(hasDerivAt_effectiveSecondaryNuc x).deriv]
        have hx0 : 0 < x := hx.1
        have h1 : 0 < 5 - (21 / 80 : ℝ) * x := by linarith [hx.2]
        have h2 : 0 < 5 - (73 / 100 : ℝ) * x := by linarith [hx.2]
        positivity
    · apply strictAntiOn_of_deriv_neg (convex_Ioi (400 / 21 : ℝ))
      · exact (continuous_iff_continuousAt.mpr fun x =>
          (hasDerivAt_effectiveSecondaryNuc x).continuousAt).continuousOn
      · intro x hx
        rw [interior_Ioi] at hx
        rw [(hasDerivAt_effectiveSecondaryNuc x).deriv]
        have hx0 : 0 < x := by linarith [hx.out]
        have h1 : 5 - (21 / 80 : ℝ) * x < 0 := by linarith [hx.out]
        have h2 : 5 - (73 / 100 : ℝ) * x < 0 := by linarith [hx.out]
        have he1 : 0 < Real.exp (-(21 / 80 : ℝ) * x) := Real.exp_pos _
        have he2 : 0 < Real.exp (-(73 / 100 : ℝ) * x) := Real.exp_pos _
        have hx4 : 0 < x ^ 4 := by positivity
        have hsum : (3082 / 1000000000000 : ℝ) * (5 - (21 / 80 : ℝ) * x) *
            Real.exp (-(21 / 80 : ℝ) * x) +
          (15239 / 100000000000 : ℝ) * (5 - (73 / 100 : ℝ) * x) *
            Real.exp (-(73 / 100 : ℝ) * x) < 0 := by nlinarith
        exact mul_neg_of_pos_of_neg hx4 hsum

/-! ### Helper lemmas for Suite 3: Universal removable-singularity function `phi(u)` -/

/-- Canonical removable-singularity Hodgkin-Huxley kernel `phi(u) = u / (1 - exp(-u))`,
    continuously extended by `phi(0) = 1`. -/
private def phiKernel (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (1 - Real.exp (-u))

private lemma one_sub_exp_neg_ne_zero {u : ℝ} (hu : u ≠ 0) : 1 - Real.exp (-u) ≠ 0 := by
  intro h
  have hexp : Real.exp (-u) = Real.exp 0 := by rw [Real.exp_zero]; linarith
  have h0 : -u = 0 := Real.exp_strictMono.injective hexp
  exact hu (by linarith)

private lemma phiKernel_pos (u : ℝ) : 0 < phiKernel u := by
  unfold phiKernel
  split_ifs with hu
  · norm_num
  · rcases lt_or_gt_of_ne hu with hlt | hgt
    · have hexp : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have hexp : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

private lemma phiKernel_lt_one_of_neg {u : ℝ} (hu : u < 0) : phiKernel u < 1 := by
  unfold phiKernel
  rw [if_neg hu.ne]
  have h1 : 1 + (-u) < Real.exp (-u) := by
    simpa [add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne)
  have hden : 1 - Real.exp (-u) < 0 := by linarith
  rw [div_lt_one_of_neg hden]
  linarith

private lemma one_lt_phiKernel_of_pos {u : ℝ} (hu : 0 < u) : 1 < phiKernel u := by
  unfold phiKernel
  rw [if_neg hu.ne']
  have h1 : 1 + (-u) < Real.exp (-u) := by
    simpa [add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hu.ne')
  have hden : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  rw [one_lt_div hden]
  linarith

private lemma tendsto_phiKernel_zero :
    Tendsto (fun u : ℝ => u / (1 - Real.exp (-u))) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-(0 : ℝ)) * (-1)) 0 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => (1 : ℝ) - Real.exp (-t))
        (0 - Real.exp (-(0 : ℝ)) * (-1)) 0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h2
    convert h3 using 1
    norm_num
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hinv := hslope.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have heq : (fun t : ℝ => (t⁻¹ • ((1 - Real.exp (-(0 + t))) - (1 - Real.exp (-(0 : ℝ)))))⁻¹) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun t : ℝ => t / (1 - Real.exp (-t))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [smul_eq_mul, zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero]
    field_simp [ht0, one_sub_exp_neg_ne_zero ht0]
  simpa using hinv.congr' heq

private lemma continuous_phiKernel : Continuous phiKernel := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst hu
    rw [continuousAt_iff_punctured_nhds]
    have h0 : phiKernel 0 = 1 := by simp [phiKernel]
    rw [h0]
    refine tendsto_phiKernel_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [phiKernel, ht0]
  · have hne : 1 - Real.exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
    have hcont : ContinuousAt (fun t : ℝ => t / (1 - Real.exp (-t))) u :=
      continuousAt_id.div (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp continuousAt_id.neg)) hne
    have hev : (fun t : ℝ => t / (1 - Real.exp (-t))) =ᶠ[nhds u] phiKernel := by
      filter_upwards [eventually_ne_nhds hu] with t ht
      simp [phiKernel, ht]
    exact hcont.congr hev

private lemma hasDerivAt_phiKernel_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt phiKernel ((1 - Real.exp (-u) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := by
  have hne : 1 - Real.exp (-u) ≠ 0 := one_sub_exp_neg_ne_zero hu
  have hden : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-u) * (-1)) u := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => (1 : ℝ) - Real.exp (-t)) (0 - Real.exp (-u) * (-1)) u :=
      (hasDerivAt_const u (1 : ℝ)).sub h2
    convert h3 using 1
    ring
  have hq : HasDerivAt (fun t : ℝ => t / (1 - Real.exp (-t)))
      ((1 * (1 - Real.exp (-u)) - u * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u :=
    (hasDerivAt_id u).div hden hne
  have hev : phiKernel =ᶠ[nhds u] (fun t : ℝ => t / (1 - Real.exp (-t))) := by
    filter_upwards [eventually_ne_nhds hu] with t ht
    simp [phiKernel, ht]
  have hq' := hq.congr_of_eventuallyEq hev
  simpa [one_mul] using hq'

private lemma strictMono_phiKernel : StrictMono phiKernel := by
  have hderiv_pos : ∀ {u : ℝ}, u ≠ 0 → 0 < deriv phiKernel u := by
    intro u hu
    rw [(hasDerivAt_phiKernel_of_ne_zero hu).deriv]
    have hden2 : 0 < (1 - Real.exp (-u)) ^ 2 := sq_pos_of_ne_zero (one_sub_exp_neg_ne_zero hu)
    have hexp_gt : 1 + u < Real.exp u := by
      simpa [add_comm] using Real.add_one_lt_exp hu
    have hnum : 0 < 1 - Real.exp (-u) - u * Real.exp (-u) := by
      have hfac : 1 - Real.exp (-u) - u * Real.exp (-u) = Real.exp (-u) * (Real.exp u - (1 + u)) := by
        rw [mul_sub, ← Real.exp_add]; simp; ring
      rw [hfac]
      exact mul_pos (Real.exp_pos _) (by linarith)
    exact div_pos hnum hden2
  have hpos_mono : StrictMonoOn phiKernel (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) continuous_phiKernel.continuousOn
      (fun x hx => by rw [interior_Ioi] at hx; exact hderiv_pos hx.out.ne')
  have hneg_mono : StrictMonoOn phiKernel (Set.Iio 0) :=
    strictMonoOn_of_deriv_pos (convex_Iio 0) continuous_phiKernel.continuousOn
      (fun x hx => by rw [interior_Iio] at hx; exact hderiv_pos hx.out.ne)
  intro x y hxy
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact hneg_mono hx hy hxy
    · simpa [phiKernel] using phiKernel_lt_one_of_neg hx
    · exact lt_trans (phiKernel_lt_one_of_neg hx) (one_lt_phiKernel_of_pos hy)
  · simpa [phiKernel] using one_lt_phiKernel_of_pos hxy
  · exact hpos_mono hx (lt_trans hx hxy) hxy

private lemma alphaMExt_eq_phi (V : ℝ) : alphaMExt V = (32 / 25 : ℝ) * phiKernel ((V + 54) / 4) := by
  unfold alphaMExt alphaM phiKernel
  by_cases h : V = -54
  · subst h; norm_num
  · have hu : (V + 54) / 4 ≠ 0 := by intro h0; exact h (by linarith)
    rw [if_neg h, if_neg hu]
    have hneg : -((V + 54) / 4) = -(V + 54) / 4 := by ring
    rw [hneg]; ring

private lemma betaMExt_eq_phi (V : ℝ) : betaMExt V = (7 / 5 : ℝ) * phiKernel (-((V + 27) / 5)) := by
  unfold betaMExt betaM phiKernel
  by_cases h : V = -27
  · subst h; norm_num
  · have hu : -((V + 27) / 5) ≠ 0 := by intro h0; exact h (by linarith)
    rw [if_neg h, if_neg hu]
    have hneg : - -((V + 27) / 5) = (V + 27) / 5 := by ring
    rw [hneg]
    have hne : Real.exp ((V + 27) / 5) - 1 ≠ 0 := by
      intro h0
      have hexp : Real.exp ((V + 27) / 5) = Real.exp 0 := by rw [Real.exp_zero]; linarith
      have : (V + 27) / 5 = 0 := Real.exp_strictMono.injective hexp
      exact h (by linarith)
    have hne2 : 1 - Real.exp ((V + 27) / 5) ≠ 0 := by intro h0; exact hne (by linarith)
    field_simp [hne, hne2]
    ring

private lemma alphaNExt_eq_phi (V : ℝ) : alphaNExt V = (4 / 25 : ℝ) * phiKernel ((V + 52) / 5) := by
  unfold alphaNExt alphaN phiKernel
  by_cases h : V = -52
  · subst h; norm_num
  · have hu : (V + 52) / 5 ≠ 0 := by intro h0; exact h (by linarith)
    rw [if_neg h, if_neg hu]
    have hneg : -((V + 52) / 5) = -(V + 52) / 5 := by ring
    rw [hneg]; ring

private lemma gateInf_strictMono_of_rates {α β : ℝ → ℝ}
    (hαpos : ∀ V, 0 < α V) (hβpos : ∀ V, 0 < β V)
    (hαmono : StrictMono α) (hβanti : StrictAnti β) :
    StrictMono (fun V => gateInf (α V) (β V)) := by
  intro V1 V2 hV
  unfold gateInf
  have ha1 := hαpos V1; have ha2 := hαpos V2
  have hb1 := hβpos V1; have hb2 := hβpos V2
  have ha : α V1 < α V2 := hαmono hV
  have hb : β V2 < β V1 := hβanti hV
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Suite 3: Hodgkin-Huxley removable singularities, monotonicity & membrane contraction -/

/-- **Theorem Suite 3 (Eqs. 3-6 Hodgkin-Huxley Gating Singularities, `[0,1]` Invariance & Membrane Contraction)**:
    (1) **Exact removable-singularity limits of Eq. (6)**: `alpha_m(V) -> 32/25 = 1.28` as
        `V -> -54`, `beta_m(V) -> 7/5 = 1.4` as `V -> -27`, and `alpha_n(V) -> 4/25 = 0.16` as
        `V -> -52`;
    (2) **Global continuity and strict positivity**: all six extended HH rate functions
        `alphaMExt, betaMExt, alphaH, betaH, alphaNExt, betaN` are continuous and strictly
        positive on all of `ℝ` (with `betaH V < 4`);
    (3) **Biophysical activation/inactivation monotonicity**: steady-state activation curves
        `m_inf(V)` and `n_inf(V)` are strictly increasing in `V`, while Na+ inactivation
        `h_inf(V)` is strictly decreasing in `V`;
    (4) **Eq. (5) `[0, 1]` positive invariance & relaxation form**: for all `α, β > 0`,
        `gateRHS α β q = -(α + β)(q - gateInf α β)` with `0 < gateInf α β < 1`,
        `gateRHS α β 0 > 0`, and `gateRHS α β 1 < 0`;
    (5) **Eqs. (3)-(4) membrane potential contraction & electrogenic pump hyperpolarization**:
        for `m, h, n ∈ [0, 1]`, `totalCond p m h n > 0`,
        `p.C * dVdt = -totalCond * (V - Veq)`, and any active pump `Ipump > 0` (`gamma > 0`)
        strictly hyperpolarizes `Veq` relative to the passive Nernst equilibrium. -/
theorem solution_hh_gating_singularities_and_membrane_bounds
    (p : NeuronParams) :
    (Tendsto alphaM (nhdsWithin (-54) {(-54 : ℝ)}ᶜ) (nhds (32 / 25 : ℝ)) ∧
     Tendsto betaM (nhdsWithin (-27) {(-27 : ℝ)}ᶜ) (nhds (7 / 5 : ℝ)) ∧
     Tendsto alphaN (nhdsWithin (-52) {(-52 : ℝ)}ᶜ) (nhds (4 / 25 : ℝ))) ∧
    (Continuous alphaMExt ∧ Continuous betaMExt ∧ Continuous alphaNExt ∧
     ∀ V : ℝ, 0 < alphaMExt V ∧ 0 < betaMExt V ∧ 0 < alphaH V ∧
       0 < betaH V ∧ betaH V < 4 ∧ 0 < alphaNExt V ∧ 0 < betaN V) ∧
    (StrictMono (fun V => gateInf (alphaMExt V) (betaMExt V)) ∧
     StrictAnti (fun V => gateInf (alphaH V) (betaH V)) ∧
     StrictMono (fun V => gateInf (alphaNExt V) (betaN V))) ∧
    (∀ α β q : ℝ, 0 < α → 0 < β →
      gateRHS α β q = -(α + β) * (q - gateInf α β) ∧
      0 < gateInf α β ∧ gateInf α β < 1 ∧
      0 < gateRHS α β 0 ∧ gateRHS α β 1 < 0) ∧
    (∀ m h n V ENa EK ECl Ipump gamma : ℝ,
      0 ≤ m → 0 ≤ h → 0 ≤ Ipump → 0 < gamma →
      0 < totalCond p m h n ∧
      p.C * dVdt p m h n V ENa EK ECl Ipump gamma =
        -totalCond p m h n * (V - Veq p m h n ENa EK ECl Ipump gamma) ∧
      (0 < Ipump → Veq p m h n ENa EK ECl Ipump gamma < Veq p m h n ENa EK ECl 0 gamma)) := by
  have hcont_aM : Continuous alphaMExt := by
    have : alphaMExt = fun V => (32 / 25 : ℝ) * phiKernel ((V + 54) / 4) := funext alphaMExt_eq_phi
    rw [this]
    exact continuous_const.mul (continuous_phiKernel.comp ((continuous_id.add continuous_const).div_const 4))
  have hcont_bM : Continuous betaMExt := by
    have : betaMExt = fun V => (7 / 5 : ℝ) * phiKernel (-((V + 27) / 5)) := funext betaMExt_eq_phi
    rw [this]
    exact continuous_const.mul (continuous_phiKernel.comp (((continuous_id.add continuous_const).div_const 5).neg))
  have hcont_aN : Continuous alphaNExt := by
    have : alphaNExt = fun V => (4 / 25 : ℝ) * phiKernel ((V + 52) / 5) := funext alphaNExt_eq_phi
    rw [this]
    exact continuous_const.mul (continuous_phiKernel.comp ((continuous_id.add continuous_const).div_const 5))
  have hpos_all : ∀ V : ℝ, 0 < alphaMExt V ∧ 0 < betaMExt V ∧ 0 < alphaH V ∧
      0 < betaH V ∧ betaH V < 4 ∧ 0 < alphaNExt V ∧ 0 < betaN V := by
    intro V
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [alphaMExt_eq_phi]; exact mul_pos (by norm_num) (phiKernel_pos _)
    · rw [betaMExt_eq_phi]; exact mul_pos (by norm_num) (phiKernel_pos _)
    · unfold alphaH; positivity
    · unfold betaH; positivity
    · unfold betaH
      have hden : 1 < 1 + Real.exp (-(V + 27) / 5) := by linarith [Real.exp_pos (-(V + 27) / 5)]
      rw [div_lt_iff₀ (by linarith)]
      linarith
    · rw [alphaNExt_eq_phi]; exact mul_pos (by norm_num) (phiKernel_pos _)
    · unfold betaN; positivity
  refine ⟨?_, ⟨hcont_aM, hcont_bM, hcont_aN, hpos_all⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hlim : Tendsto alphaMExt (nhdsWithin (-54) {(-54 : ℝ)}ᶜ) (nhds (32 / 25 : ℝ)) := by
        have h0 := (hcont_aM.continuousAt (x := (-54 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(-54 : ℝ)}ᶜ))
        have hv : alphaMExt (-54) = 32 / 25 := by simp [alphaMExt]
        rwa [hv] at h0
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with V hV
      have hne : V ≠ -54 := hV
      simp [alphaMExt, hne]
    · have hlim : Tendsto betaMExt (nhdsWithin (-27) {(-27 : ℝ)}ᶜ) (nhds (7 / 5 : ℝ)) := by
        have h0 := (hcont_bM.continuousAt (x := (-27 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(-27 : ℝ)}ᶜ))
        have hv : betaMExt (-27) = 7 / 5 := by simp [betaMExt]
        rwa [hv] at h0
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with V hV
      have hne : V ≠ -27 := hV
      simp [betaMExt, hne]
    · have hlim : Tendsto alphaNExt (nhdsWithin (-52) {(-52 : ℝ)}ᶜ) (nhds (4 / 25 : ℝ)) := by
        have h0 := (hcont_aN.continuousAt (x := (-52 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(-52 : ℝ)}ᶜ))
        have hv : alphaNExt (-52) = 4 / 25 := by simp [alphaNExt]
        rwa [hv] at h0
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with V hV
      have hne : V ≠ -52 := hV
      simp [alphaNExt, hne]
  · refine ⟨?_, ?_, ?_⟩
    · apply gateInf_strictMono_of_rates (fun V => (hpos_all V).1) (fun V => (hpos_all V).2.1)
      · intro V1 V2 hV
        rw [alphaMExt_eq_phi, alphaMExt_eq_phi]
        exact mul_lt_mul_of_pos_left (strictMono_phiKernel (by linarith)) (by norm_num)
      · intro V1 V2 hV
        rw [betaMExt_eq_phi, betaMExt_eq_phi]
        exact mul_lt_mul_of_pos_left (strictMono_phiKernel (by linarith)) (by norm_num)
    · intro V1 V2 hV
      unfold gateInf
      have ha1 := (hpos_all V1).2.2.1; have ha2 := (hpos_all V2).2.2.1
      have hb1 := (hpos_all V1).2.2.2.1; have hb2 := (hpos_all V2).2.2.2.1
      have ha : alphaH V2 < alphaH V1 := by
        unfold alphaH
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
      have hb : betaH V1 < betaH V2 := by
        unfold betaH
        have hexp : Real.exp (-(V2 + 27) / 5) < Real.exp (-(V1 + 27) / 5) :=
          Real.exp_lt_exp.mpr (by linarith)
        exact div_lt_div_of_pos_left (by norm_num) (by linarith [Real.exp_pos (-(V2 + 27) / 5)])
          (by linarith)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · apply gateInf_strictMono_of_rates (fun V => (hpos_all V).2.2.2.2.2.1)
        (fun V => (hpos_all V).2.2.2.2.2.2)
      · intro V1 V2 hV
        rw [alphaNExt_eq_phi, alphaNExt_eq_phi]
        exact mul_lt_mul_of_pos_left (strictMono_phiKernel (by linarith)) (by norm_num)
      · intro V1 V2 hV
        unfold betaN
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
  · intro α β q hα hβ
    have hsum : α + β ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold gateRHS gateInf; field_simp [hsum]; ring
    · unfold gateInf; exact div_pos hα (by linarith)
    · unfold gateInf; rw [div_lt_one (by linarith)]; linarith
    · unfold gateRHS; linarith
    · unfold gateRHS; linarith
  · intro m h n V ENa EK ECl Ipump gamma hm hh _hIp hgam
    have hgtot : 0 < totalCond p m h n := by
      unfold totalCond
      have h1 : 0 ≤ p.GNa * m ^ 3 * h := by
        have := p.hGNa.le; positivity
      have h2 : 0 ≤ p.GK * n ^ 4 := by
        have := p.hGK.le; positivity
      have h3 := p.hGNaL; have h4 := p.hGKL; have h5 := p.hGClL
      linarith
    refine ⟨hgtot, ?_, ?_⟩
    · unfold dVdt INa IK ICl Veq totalCond
      have hCne : p.C ≠ 0 := p.hC.ne'
      have hgne : totalCond p m h n ≠ 0 := hgtot.ne'
      unfold totalCond at hgne
      field_simp [hCne, hgne]
      ring
    · intro hIp_pos
      unfold Veq
      rw [div_lt_div_iff_of_pos_right hgtot]
      have : 0 < Ipump / gamma := div_pos hIp_pos hgam
      simp only [zero_div]
      linarith

/-! ### Helper exponential-bound lemmas for concrete physiological witnesses -/

private lemma exp_half_gt : (164 / 100 : ℝ) < Real.exp (1 / 2 : ℝ) := by
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

private lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < (165 / 100 : ℝ) := by
  have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos := Real.exp_pos (1 / 2 : ℝ)
  nlinarith

private lemma exp_nat_mul_one (k : ℕ) : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
  rw [← Real.exp_nat_mul, mul_one]

/-! ### Suite 4: Chloride Nernst Erratum 3 & resting membrane potential reversal -/

/-- **Theorem Suite 4 (Eq. 7 Chloride Nernst Potential Erratum 3 & Resting Polarity Reversal)**:
    Audits raw XML Eq. (7) (`E_Cl = 26.64 ln([Cl^+]_o / [Cl^+]_i)`):
    (1) Exact sign inversion `EClPub ClOut ClIn = -EClRep ClOut ClIn`;
    (2) For every physiological chloride gradient `0 < ClIn < ClOut`,
        `EClRep < 0 < EClPub` with exact discrepancy `(1332/25) ln(ClOut / ClIn) > 0`;
    (3) Exact equilibrium membrane potential shift in Eqs. (3)-(4):
        `Veq_pub - Veq_rep = (G_ClL / totalCond) * (1332/25) ln(ClOut / ClIn) > 0`, where
        chloride leak accounts for `1000 / 1747 > 1/2` (`57.24%`) of Table 2 resting conductance;
    (4) Concrete physiological witness (`Na_o=145, Na_i=15, K_o=3.5, K_i=140, Cl_o=130, Cl_i=6`,
        Table 2 leak rest): `Veq_rep < -60 mV` (hyperpolarized rest) whereas `Veq_pub > +20 mV`
        (spurious depolarization, polarity reversal of `> 80 mV`);
    (5) Repaired chloride leak current `ICl p V (EClRep ClOut ClIn)` strictly opposes
        depolarization (`> 0` iff `V > EClRep`). -/
theorem solution_nernst_chloride_erratum_and_resting_potential_shift
    (p : NeuronParams) :
    (∀ ClOut ClIn : ℝ, 0 < ClOut → 0 < ClIn →
      EClPub ClOut ClIn = -EClRep ClOut ClIn ∧
      (ClIn < ClOut →
        EClRep ClOut ClIn < 0 ∧ 0 < EClPub ClOut ClIn ∧
        EClPub ClOut ClIn - EClRep ClOut ClIn = (1332 / 25 : ℝ) * Real.log (ClOut / ClIn))) ∧
    (∀ m h n ENa EK ClOut ClIn Ipump gamma : ℝ,
      0 ≤ m → 0 ≤ h → 0 < ClIn → ClIn < ClOut →
      Veq p m h n ENa EK (EClPub ClOut ClIn) Ipump gamma -
        Veq p m h n ENa EK (EClRep ClOut ClIn) Ipump gamma =
      (p.GClL / totalCond p m h n) * ((1332 / 25 : ℝ) * Real.log (ClOut / ClIn)) ∧
      0 < Veq p m h n ENa EK (EClPub ClOut ClIn) Ipump gamma -
        Veq p m h n ENa EK (EClRep ClOut ClIn) Ipump gamma) ∧
    (witnessNeuron.GClL / totalCond witnessNeuron 0 0 0 = 1000 / 1747 ∧
      (1 / 2 : ℝ) < witnessNeuron.GClL / totalCond witnessNeuron 0 0 0) ∧
    (Veq witnessNeuron 0 0 0 (nernstCation 145 15) (nernstCation (7 / 2) 140)
        (EClRep 130 6) 0 1 < -60 ∧
      20 < Veq witnessNeuron 0 0 0 (nernstCation 145 15) (nernstCation (7 / 2) 140)
        (EClPub 130 6) 0 1) ∧
    (∀ V ClOut ClIn : ℝ, 0 < ICl p V (EClRep ClOut ClIn) ↔ EClRep ClOut ClIn < V) := by
  have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hlog_inv : ∀ ClOut ClIn : ℝ, 0 < ClOut → 0 < ClIn →
      Real.log (ClIn / ClOut) = -Real.log (ClOut / ClIn) := by
    intro ClOut ClIn hO hI
    rw [Real.log_div hI.ne' hO.ne', Real.log_div hO.ne' hI.ne']; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ClOut ClIn hO hI
    have hflip : EClPub ClOut ClIn = -EClRep ClOut ClIn := by
      unfold EClPub EClRep; rw [hlog_inv ClOut ClIn hO hI]; ring
    refine ⟨hflip, ?_⟩
    intro hlt
    have hgt1 : 1 < ClOut / ClIn := (one_lt_div hI).mpr hlt
    have hlogp : 0 < Real.log (ClOut / ClIn) := Real.log_pos hgt1
    have hpub : 0 < EClPub ClOut ClIn := by unfold EClPub; positivity
    refine ⟨by linarith, hpub, ?_⟩
    rw [hflip]; unfold EClRep; rw [hlog_inv ClOut ClIn hO hI]; ring
  · intro m h n ENa EK ClOut ClIn Ipump gamma hm hh hI hlt
    have hO : 0 < ClOut := lt_trans hI hlt
    have hgtot : 0 < totalCond p m h n := by
      unfold totalCond
      have h1 : 0 ≤ p.GNa * m ^ 3 * h := by have := p.hGNa.le; positivity
      have h2 : 0 ≤ p.GK * n ^ 4 := by have := p.hGK.le; positivity
      linarith [p.hGNaL, p.hGKL, p.hGClL]
    have hdiff : EClPub ClOut ClIn - EClRep ClOut ClIn =
        (1332 / 25 : ℝ) * Real.log (ClOut / ClIn) := by
      unfold EClPub EClRep; rw [hlog_inv ClOut ClIn hO hI]; ring
    have heq : Veq p m h n ENa EK (EClPub ClOut ClIn) Ipump gamma -
        Veq p m h n ENa EK (EClRep ClOut ClIn) Ipump gamma =
        (p.GClL / totalCond p m h n) * ((1332 / 25 : ℝ) * Real.log (ClOut / ClIn)) := by
      unfold Veq
      rw [← hdiff]
      field_simp [hgtot.ne']
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hlogp : 0 < Real.log (ClOut / ClIn) := Real.log_pos ((one_lt_div hI).mpr hlt)
    have hG := p.hGClL
    positivity
  · constructor
    · unfold witnessNeuron totalCond; norm_num
    · unfold witnessNeuron totalCond; norm_num
  · -- Concrete physiological bounds via elementary powers of e
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_half_gt := exp_half_gt
    have he_half_lt := exp_half_lt
    -- 2 < ln(145/15) < 5/2
    have hNa_hi : Real.log (145 / 15 : ℝ) < 5 / 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have hsplit : Real.exp (5 / 2 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (1 / 2 : ℝ) := by
        rw [← exp_nat_mul_one 2, ← Real.exp_add]; norm_num
      rw [hsplit]
      have h2 : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      nlinarith
    have hNa_lo : (2 : ℝ) < Real.log (145 / 15 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h2 : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← exp_nat_mul_one 2]; norm_num
      rw [h2]; nlinarith
    -- -4 < ln((7/2)/140) = -ln(40) < -7/2
    have hK_eq : Real.log ((7 / 2 : ℝ) / 140) = -Real.log 40 := by
      have : (7 / 2 : ℝ) / 140 = (40 : ℝ)⁻¹ := by norm_num
      rw [this, Real.log_inv]
    have h40_lo : (7 / 2 : ℝ) < Real.log 40 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hsplit : Real.exp (7 / 2 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (1 / 2 : ℝ) := by
        rw [← exp_nat_mul_one 3, ← Real.exp_add]; norm_num
      rw [hsplit]
      have h3 : (Real.exp 1) ^ 3 < (2.7182818286 : ℝ) ^ 3 := by
        have h2 : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have h40_hi : Real.log 40 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h4 : Real.exp (4 : ℝ) = (Real.exp 1) ^ 4 := by rw [← exp_nat_mul_one 4]; norm_num
      rw [h4]
      have h2 : (2.7182818283 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      have h4b : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by nlinarith
      linarith
    -- 3 < ln(130/6)
    have hCl_lo : (3 : ℝ) < Real.log (130 / 6 : ℝ) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← exp_nat_mul_one 3]; norm_num
      rw [h3]
      have h2 : (Real.exp 1) ^ 2 < (2.7182818286 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hCl_rep_eq : EClRep 130 6 = -(666 / 25 : ℝ) * Real.log (130 / 6 : ℝ) := by
      unfold EClRep; rw [hlog_inv 130 6 (by norm_num) (by norm_num)]; ring
    constructor
    · unfold Veq totalCond witnessNeuron nernstCation
      rw [hK_eq, hCl_rep_eq]
      norm_num
      linarith
    · unfold Veq totalCond witnessNeuron nernstCation EClPub
      rw [hK_eq]
      norm_num
      linarith
  · intro V ClOut ClIn
    unfold ICl
    constructor
    · intro h; nlinarith [p.hGClL]
    · intro h; exact mul_pos p.hGClL (sub_pos.mpr h)

/-! ### Suite 5: Ion-count & charge-voltage conservation (Eq. 8) & NKCC1 Erratum 4 (Eq. 15) -/

/-- **Theorem Suite 5 (Eq. 8 Ion/Charge Conservation & Eq. 15 NKCC1 Missing-Parentheses Erratum 4)**:
    (1) **Exact ion-number conservation & charge-voltage invariant in Eq. (8)**: with dynamic
        `beta = Vol_i / Vol_o` and `gamma = S / (Vol_i F)`:
        - `dNNao + dNNai = 0` (exact total Na+ conservation),
        - `dNClo + dNCli = 0` (exact total Cl- conservation),
        - `dNKo + dNKi = -(1/tau)(I_diff + I_glia + 2 I_gliapump) Vol_o` (exact open K+ balance),
        - `dNKi + dNNai - dNCli = (S / (tau F)) * (p.C * dVdt)` (exact electro-diffusive
          charge-voltage coupling, independent of `Vol_i`, `Ikcc2`, and `Inkcc1`, confirming
          electroneutrality of KCC2/NKCC1 and `3 Na+ : 2 K+` pump consistency with Eq. 3);
    (2) **Static-beta breakdown**: substituting static `beta_0 != Vol_i / Vol_o` breaks Na+
        conservation by `(1/tau)(gamma I_Na + 3 I_pump + I_nkcc1)(beta_0 Vol_o - Vol_i)`;
    (3) **KCC2 Eq. (14) & Repaired NKCC1 Eq. (15) thermodynamic equilibrium**:
        `Ikcc2Fn = 0 <-> Ki Cli = Ko Clo` and
        `Inkcc1Rep = Unkcc1 * fNKCC1 Ko * ln((Nai Ki Cli^2) / (Nao Ko Clo^2))`, vanishing iff
        exact `1:1:2` electroneutral balance `Nai Ki Cli^2 = Nao Ko Clo^2` holds (or `Unkcc1 = 0`);
    (4) **Published Erratum 4 (Eq. 15 missing outer parentheses, raw XML `FD37`)**:
        - Knockout failure: at `Unkcc1 = 0`, `Inkcc1Pub = ln((Nai Cli)/(Nao Clo)) != 0` whenever
          `Nai Cli != Nao Clo`;
        - Thermodynamic equilibrium violation: for `0 < Unkcc1 <= 1` (covering Table 2's `0.1`)
          and ANY positive state at exact equilibrium `Nai Ki Cli^2 = Nao Ko Clo^2` with
          `Nai Cli != Nao Clo`, `Inkcc1Rep = 0` while `Inkcc1Pub != 0`;
        - Resting physiological gate-bypass catastrophe (Table 2 `Unkcc1 = 0.1`, resting
          `Na_i=15, Na_o=145, K_i=140, K_o=3.5, Cl_i=6, Cl_o=130`):
          `|Inkcc1Rep| < 10^-5` whereas `Inkcc1Pub < -5` (`> 500,000x` spurious flux!). -/
theorem solution_ion_charge_conservation_and_nkcc1_erratum
    (p : NeuronParams) :
    (∀ tau S F Vol_o Vol_i m h n V ENa EK ECl Ipump Idiff Iglia Igliapump Ikcc2 Inkcc1 : ℝ,
      Vol_o ≠ 0 → Vol_i ≠ 0 → S ≠ 0 → F ≠ 0 →
      let beta := Vol_i / Vol_o
      let gamma := S / (Vol_i * F)
      let INaval := INa p m h V ENa
      let IKval := IK p n V EK
      let IClval := ICl p V ECl
      dNNao tau gamma beta Vol_o INaval Ipump Inkcc1 +
        dNNai tau gamma Vol_i INaval Ipump Inkcc1 = 0 ∧
      dNClo tau gamma beta Vol_o IClval Ikcc2 Inkcc1 +
        dNCli tau gamma Vol_i IClval Ikcc2 Inkcc1 = 0 ∧
      dNKo tau gamma beta Vol_o IKval Ipump Idiff Iglia Igliapump Ikcc2 Inkcc1 +
        dNKi tau gamma Vol_i IKval Ipump Ikcc2 Inkcc1 =
        -(1 / tau) * (Idiff + Iglia + 2 * Igliapump) * Vol_o ∧
      dNKi tau gamma Vol_i IKval Ipump Ikcc2 Inkcc1 +
        dNNai tau gamma Vol_i INaval Ipump Inkcc1 -
        dNCli tau gamma Vol_i IClval Ikcc2 Inkcc1 =
        (S / (tau * F)) * (p.C * dVdt p m h n V ENa EK ECl Ipump gamma)) ∧
    (∀ tau gamma beta0 Vol_o Vol_i INaval Ipump Inkcc1 : ℝ,
      dNNao tau gamma beta0 Vol_o INaval Ipump Inkcc1 +
        dNNai tau gamma Vol_i INaval Ipump Inkcc1 =
      (1 / tau) * (gamma * INaval + 3 * Ipump + Inkcc1) * (beta0 * Vol_o - Vol_i)) ∧
    (∀ Ukcc2 Ki Cli Ko Clo : ℝ, 0 < Ukcc2 → 0 < Ki → 0 < Cli → 0 < Ko → 0 < Clo →
      (Ikcc2Fn Ukcc2 Ki Cli Ko Clo = 0 ↔ Ki * Cli = Ko * Clo)) ∧
    (∀ Unkcc1 Ki Cli Ko Clo Nai Nao : ℝ,
      0 < Ki → 0 < Cli → 0 < Ko → 0 < Clo → 0 < Nai → 0 < Nao →
      Inkcc1Rep Unkcc1 Ki Cli Ko Clo Nai Nao =
        Unkcc1 * fNKCC1 Ko * Real.log (Nai * Ki * Cli ^ 2 / (Nao * Ko * Clo ^ 2)) ∧
      (0 < Unkcc1 →
        (Inkcc1Rep Unkcc1 Ki Cli Ko Clo Nai Nao = 0 ↔
          Nai * Ki * Cli ^ 2 = Nao * Ko * Clo ^ 2))) ∧
    (∀ Ki Cli Ko Clo Nai Nao : ℝ, 0 < Nai → 0 < Cli → 0 < Nao → 0 < Clo →
      Nai * Cli ≠ Nao * Clo →
      Inkcc1Rep 0 Ki Cli Ko Clo Nai Nao = 0 ∧ Inkcc1Pub 0 Ki Cli Ko Clo Nai Nao ≠ 0) ∧
    (∀ Unkcc1 Ki Cli Ko Clo Nai Nao : ℝ,
      0 < Unkcc1 → Unkcc1 ≤ 1 →
      0 < Ki → 0 < Cli → 0 < Ko → 0 < Clo → 0 < Nai → 0 < Nao →
      Nai * Ki * Cli ^ 2 = Nao * Ko * Clo ^ 2 → Nai * Cli ≠ Nao * Clo →
      Inkcc1Rep Unkcc1 Ki Cli Ko Clo Nai Nao = 0 ∧
      Inkcc1Pub Unkcc1 Ki Cli Ko Clo Nai Nao =
        (1 - Unkcc1 * fNKCC1 Ko) * Real.log (Nai * Cli / (Nao * Clo)) ∧
      Inkcc1Pub Unkcc1 Ki Cli Ko Clo Nai Nao ≠ 0) ∧
    (|Inkcc1Rep witnessNeuron.Unkcc1 140 6 (7 / 2) 130 15 145| < (10 : ℝ) ^ (-5 : ℤ) ∧
      Inkcc1Pub witnessNeuron.Unkcc1 140 6 (7 / 2) 130 15 145 < -5) := by
  have hf_bounds : ∀ Ko : ℝ, 0 < fNKCC1 Ko ∧ fNKCC1 Ko < 1 := by
    intro Ko
    unfold fNKCC1
    have he := Real.exp_pos (16 - Ko)
    exact ⟨div_pos one_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hnkcc_log : ∀ Ki Cli Ko Clo Nai Nao : ℝ,
      0 < Ki → 0 < Cli → 0 < Ko → 0 < Clo → 0 < Nai → 0 < Nao →
      Real.log (Ki * Cli / (Ko * Clo)) + Real.log (Nai * Cli / (Nao * Clo)) =
        Real.log (Nai * Ki * Cli ^ 2 / (Nao * Ko * Clo ^ 2)) := by
    intro Ki Cli Ko Clo Nai Nao hKi hCli hKo hClo hNai hNao
    have h1 : Ki * Cli / (Ko * Clo) ≠ 0 := by positivity
    have h2 : Nai * Cli / (Nao * Clo) ≠ 0 := by positivity
    rw [← Real.log_mul h1 h2]
    congr 1
    field_simp [hKo.ne', hClo.ne', hNao.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau S F Vol_o Vol_i m h n V ENa EK ECl Ipump Idiff Iglia Igliapump Ikcc2 Inkcc1
      hVo hVi hS hF
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dNNao dNNai; field_simp [hVo]; ring
    · unfold dNClo dNCli; field_simp [hVo]; ring
    · unfold dNKo dNKi; field_simp [hVo]; ring
    · unfold dNKi dNNai dNCli dVdt
      have hCne : p.C ≠ 0 := p.hC.ne'
      have hgam : S / (Vol_i * F) ≠ 0 := div_ne_zero hS (mul_ne_zero hVi hF)
      field_simp [hCne, hVi, hF, hS, hgam]
      ring
  · intro tau gamma beta0 Vol_o Vol_i INaval Ipump Inkcc1
    unfold dNNao dNNai; ring
  · intro Ukcc2 Ki Cli Ko Clo hU hKi hCli hKo hClo
    unfold Ikcc2Fn
    rw [mul_eq_zero, or_iff_right hU.ne']
    have hpos : 0 < Ki * Cli / (Ko * Clo) := by positivity
    rw [Real.log_eq_zero]
    constructor
    · intro h
      rcases h with h0 | h1 | hm1
      · linarith
      · exact (div_eq_one_iff_eq (by positivity)).mp h1
      · linarith
    · intro heq
      right; left
      exact (div_eq_one_iff_eq (by positivity)).mpr heq
  · intro Unkcc1 Ki Cli Ko Clo Nai Nao hKi hCli hKo hClo hNai hNao
    have hcomb : Inkcc1Rep Unkcc1 Ki Cli Ko Clo Nai Nao =
        Unkcc1 * fNKCC1 Ko * Real.log (Nai * Ki * Cli ^ 2 / (Nao * Ko * Clo ^ 2)) := by
      unfold Inkcc1Rep
      rw [hnkcc_log Ki Cli Ko Clo Nai Nao hKi hCli hKo hClo hNai hNao]
    refine ⟨hcomb, ?_⟩
    intro hU
    rw [hcomb]
    have hUf : Unkcc1 * fNKCC1 Ko ≠ 0 := (mul_pos hU (hf_bounds Ko).1).ne'
    rw [mul_eq_zero, or_iff_right hUf]
    have hpos : 0 < Nai * Ki * Cli ^ 2 / (Nao * Ko * Clo ^ 2) := by positivity
    rw [Real.log_eq_zero]
    constructor
    · intro h
      rcases h with h0 | h1 | hm1
      · linarith
      · exact (div_eq_one_iff_eq (by positivity)).mp h1
      · linarith
    · intro heq
      right; left
      exact (div_eq_one_iff_eq (by positivity)).mpr heq
  · intro Ki Cli Ko Clo Nai Nao hNai hCli hNao hClo hneq
    refine ⟨by unfold Inkcc1Rep; ring, ?_⟩
    unfold Inkcc1Pub
    simp only [zero_mul, zero_add]
    have hpos : 0 < Nai * Cli / (Nao * Clo) := by positivity
    intro hlog
    rw [Real.log_eq_zero] at hlog
    rcases hlog with h0 | h1 | hm1
    · linarith
    · exact hneq ((div_eq_one_iff_eq (by positivity)).mp h1)
    · linarith
  · intro Unkcc1 Ki Cli Ko Clo Nai Nao hU hU1 hKi hCli hKo hClo hNai hNao heq hneq
    have hsum0 : Real.log (Ki * Cli / (Ko * Clo)) + Real.log (Nai * Cli / (Nao * Clo)) = 0 := by
      rw [hnkcc_log Ki Cli Ko Clo Nai Nao hKi hCli hKo hClo hNai hNao, heq,
        div_self (by positivity), Real.log_one]
    have hrep0 : Inkcc1Rep Unkcc1 Ki Cli Ko Clo Nai Nao = 0 := by
      unfold Inkcc1Rep; rw [hsum0, mul_zero]
    have hKeq : Real.log (Ki * Cli / (Ko * Clo)) = -Real.log (Nai * Cli / (Nao * Clo)) := by
      linarith
    have hpub_eq : Inkcc1Pub Unkcc1 Ki Cli Ko Clo Nai Nao =
        (1 - Unkcc1 * fNKCC1 Ko) * Real.log (Nai * Cli / (Nao * Clo)) := by
      unfold Inkcc1Pub; rw [hKeq]; ring
    refine ⟨hrep0, hpub_eq, ?_⟩
    rw [hpub_eq]
    have hfac_pos : 0 < 1 - Unkcc1 * fNKCC1 Ko := by
      have hf := hf_bounds Ko
      nlinarith
    have hlog_ne : Real.log (Nai * Cli / (Nao * Clo)) ≠ 0 := by
      have hpos : 0 < Nai * Cli / (Nao * Clo) := by positivity
      intro hlog
      rw [Real.log_eq_zero] at hlog
      rcases hlog with h0 | h1 | hm1
      · linarith
      · exact hneq ((div_eq_one_iff_eq (by positivity)).mp h1)
      · linarith
    exact mul_ne_zero hfac_pos.ne' hlog_ne
  · -- Concrete resting physiological witness at Table 2 Unkcc1 = 1/10
    have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    -- Bound fNKCC1 (7/2) = 1 / (1 + exp(25/2)) < 1 / 150000
    have hexp12 : (150000 : ℝ) < Real.exp (25 / 2 : ℝ) := by
      have h12 : Real.exp (12 : ℝ) = (Real.exp 1) ^ 12 := by rw [← exp_nat_mul_one 12]; norm_num
      have hle : Real.exp (12 : ℝ) ≤ Real.exp (25 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      have hp : (2.7182818283 : ℝ) ^ 12 < (Real.exp 1) ^ 12 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      have hnum : (150000 : ℝ) < (2.7182818283 : ℝ) ^ 12 := by norm_num
      linarith
    have hf_small : fNKCC1 (7 / 2 : ℝ) < 1 / 150000 := by
      unfold fNKCC1
      have hden : (150000 : ℝ) < 1 + Real.exp (16 - (7 / 2 : ℝ)) := by
        have : (16 : ℝ) - 7 / 2 = 25 / 2 := by norm_num
        rw [this]; linarith
      exact one_div_lt_one_div_of_lt (by norm_num) hden
    -- Bound |log((15*140*36)/(145*(7/2)*16900))| < 5
    have hcomb_eq : Inkcc1Rep witnessNeuron.Unkcc1 140 6 (7 / 2) 130 15 145 =
        (1 / 10 : ℝ) * fNKCC1 (7 / 2 : ℝ) *
          Real.log (15 * 140 * 6 ^ 2 / (145 * (7 / 2) * 130 ^ 2)) := by
      unfold Inkcc1Rep witnessNeuron
      rw [hnkcc_log 140 6 (7 / 2) 130 15 145 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)]
    have hratio_eq : (15 * 140 * 6 ^ 2 / (145 * (7 / 2 : ℝ) * 130 ^ 2)) = (1512 / 171535 : ℝ) := by
      norm_num
    have hlog_neg : Real.log (1512 / 171535 : ℝ) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    have hlog_gt : (-5 : ℝ) < Real.log (1512 / 171535 : ℝ) := by
      have hinv : Real.log (1512 / 171535 : ℝ) = -Real.log (171535 / 1512 : ℝ) := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]; ring
      rw [hinv]
      have hlt5 : Real.log (171535 / 1512 : ℝ) < 5 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have h5 : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by rw [← exp_nat_mul_one 5]; norm_num
        rw [h5]
        have hp : (2.7182818283 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        have hnum : (171535 / 1512 : ℝ) < (2.7182818283 : ℝ) ^ 5 := by norm_num
        linarith
      linarith
    constructor
    · rw [hcomb_eq, hratio_eq, abs_mul, abs_mul]
      have hfpos := (hf_bounds (7 / 2 : ℝ)).1
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10), abs_of_pos hfpos, abs_of_neg hlog_neg]
      have h1 : -(Real.log (1512 / 171535 : ℝ)) < 5 := by linarith
      have h2 : (1 / 10 : ℝ) * fNKCC1 (7 / 2 : ℝ) * -(Real.log (1512 / 171535 : ℝ)) <
          (1 / 10 : ℝ) * (1 / 150000) * 5 := by
        have hmul1 : (1 / 10 : ℝ) * fNKCC1 (7 / 2 : ℝ) < (1 / 10 : ℝ) * (1 / 150000) := by linarith
        nlinarith
      norm_num at h2 ⊢
      linarith
    · -- Show Inkcc1Pub < -5
      unfold Inkcc1Pub witnessNeuron
      have hKCl_lt1 : Real.log (140 * 6 / ((7 / 2 : ℝ) * 130)) < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith
      have hNaCl_lt : Real.log (15 * 6 / (145 * 130 : ℝ)) < -(51 / 10 : ℝ) := by
        have hinv : Real.log (15 * 6 / (145 * 130 : ℝ)) = -Real.log (1885 / 9 : ℝ) := by
          have : (15 * 6 / (145 * 130 : ℝ)) = (1885 / 9 : ℝ)⁻¹ := by norm_num
          rw [this, Real.log_inv]
        rw [hinv]
        have hgt : (51 / 10 : ℝ) < Real.log (1885 / 9 : ℝ) := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have he01 : Real.exp (1 / 10 : ℝ) < 12 / 10 := by
            have hpow : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            by_contra hge
            push Not at hge
            have h10 : ((12 / 10 : ℝ)) ^ 10 ≤ (Real.exp (1 / 10 : ℝ)) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) hge 10
            rw [hpow] at h10
            have hnum : (2.7182818286 : ℝ) < (12 / 10 : ℝ) ^ 10 := by norm_num
            linarith
          have hsplit : Real.exp (51 / 10 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (1 / 10 : ℝ) := by
            rw [← exp_nat_mul_one 5, ← Real.exp_add]; norm_num
          rw [hsplit]
          have hp5 : (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
            pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
          have hprod : (Real.exp 1) ^ 5 * Real.exp (1 / 10 : ℝ) <
              (2.7182818286 : ℝ) ^ 5 * (12 / 10 : ℝ) :=
            mul_lt_mul'' hp5 he01 (by positivity) (Real.exp_pos _).le
          have hnum : (2.7182818286 : ℝ) ^ 5 * (12 / 10 : ℝ) < (1885 / 9 : ℝ) := by norm_num
          linarith
        linarith
      have hfpos := (hf_bounds (7 / 2 : ℝ)).1
      have hterm1 : (1 / 10 : ℝ) * fNKCC1 (7 / 2 : ℝ) *
          Real.log (140 * 6 / ((7 / 2 : ℝ) * 130)) < 1 / 10 := by
        nlinarith
      linarith

/-! ### Suite 6: Osmotic volume Erratum 5, swelling invariance & Eq. (22) K+ diffusion collapse -/

/-- **Theorem Suite 6 (Eqs. 17-22 Osmotic Volume Erratum 5, Swelling Invariance & Tortuosity Feedback)**:
    (1) **Published Erratum 5 (Eq. 21 `beta` vs. `beta_0` circularity, raw XML `FD43`)**:
        substituting dynamic `beta = Vol_i / Vol_o` into Eq. (21) satisfies the exact identity
        `Vol_o - VoloPubRHS Voli0 Voli Volo = (Voli - Voli0) * (Volo + Voli) / Voli`, forcing
        `Voli = Voli0` (zero swelling) for every positive solution `(Voli > 0, Volo > 0)` and
        admitting NO positive `Volo > 0` whenever `Voli > Voli0`;
    (2) **Repaired Eq. (21) tissue volume conservation & Eq. (17)-(20) swelling invariant box**:
        for `beta0 > 0`, `Voli + VoloRep beta0 Voli0 Voli = (1 + 1/beta0) Voli0`, and in the
        entire swelling regime `pio <= pii`:
        - `Voli0 <= VoliStar Voli0 pio pii < (11029/10000) Voli0` (strictly increasing in
          `pii - pio`, equaling `Voli0` at osmotic equilibrium `pio = pii`),
        - Eq. (20) `dVoliDt` points inward on `[Voli0, (11029/10000) Voli0]`,
        - At Table 2's `beta_0 = 7`, for every `Voli ∈ [Voli0, (11029/10000) Voli0)`:
          strict ECS floor `(2797/10000) Volo0 < VoloRep <= Volo0` (`<= 72.03%` shrinkage),
          exact maximal compression `1 <= Volo0 / VoloRep < 10000/2797`, and exact dynamic
          ratio ceiling `7 <= Voli / VoloRep < 77203/2797`;
    (3) **Eq. (17) extreme extracellular hyperosmolarity negativity threshold**:
        for `Voli0 > 0`, `0 < VoliStar Voli0 pio pii <-> pio - pii < 20 * Real.log (11029 / 1029)`;
    (4) **Eq. (22) swelling-induced K+ diffusive clearance collapse (positive feedback)**:
        `epsKVol epsKMax O2bath beta` is strictly decreasing in `beta`, strictly increasing in
        `O2bath`, equals exactly `(1/2) * epsKNoVol` at the crossover `beta = 20` (where
        `VoloRep / Volo0 = 8/21` for `beta0 = 7`), and suppresses lateral K+ diffusion by more
        than `30x` at `beta = 27` vs. resting `beta = 7` (`epsKVol(..., 27) / epsKVol(..., 7) < 1/30`). -/
theorem solution_osmotic_volume_erratum_and_tortuosity_feedback
    (p : NeuronParams) :
    (∀ Voli0 Voli Volo : ℝ, 0 < Voli → 0 < Volo →
      Volo - VoloPubRHS Voli0 Voli Volo = (Voli - Voli0) * (Volo + Voli) / Voli ∧
      (Volo = VoloPubRHS Voli0 Voli Volo → Voli = Voli0) ∧
      (Voli0 < Voli → Volo ≠ VoloPubRHS Voli0 Voli Volo)) ∧
    (∀ Voli0 pio pii : ℝ, 0 < Voli0 →
      VoliStar Voli0 pio pio = Voli0 ∧
      (pio ≤ pii →
        Voli0 ≤ VoliStar Voli0 pio pii ∧
        VoliStar Voli0 pio pii < (11029 / 10000 : ℝ) * Voli0 ∧
        0 ≤ dVoliDt Voli0 pio pii Voli0 ∧
        dVoliDt Voli0 pio pii ((11029 / 10000 : ℝ) * Voli0) < 0)) ∧
    (∀ Voli0 Voli : ℝ, 0 < Voli0 →
      let Volo0 := Voli0 / witnessNeuron.beta0
      Voli + VoloRep witnessNeuron.beta0 Voli0 Voli = Voli0 + Volo0 ∧
      (Voli0 ≤ Voli → Voli < (11029 / 10000 : ℝ) * Voli0 →
        (2797 / 10000 : ℝ) * Volo0 < VoloRep witnessNeuron.beta0 Voli0 Voli ∧
        VoloRep witnessNeuron.beta0 Voli0 Voli ≤ Volo0 ∧
        1 ≤ Volo0 / VoloRep witnessNeuron.beta0 Voli0 Voli ∧
        Volo0 / VoloRep witnessNeuron.beta0 Voli0 Voli < 10000 / 2797 ∧
        7 ≤ Voli / VoloRep witnessNeuron.beta0 Voli0 Voli ∧
        Voli / VoloRep witnessNeuron.beta0 Voli0 Voli < 77203 / 2797)) ∧
    (∀ Voli0 pio pii : ℝ, 0 < Voli0 →
      (0 < VoliStar Voli0 pio pii ↔ pio - pii < 20 * Real.log (11029 / 1029 : ℝ))) ∧
    ((∀ O2bath : ℝ, StrictAnti (fun beta => epsKVol p.epsKMax O2bath beta)) ∧
     (∀ beta : ℝ, StrictMono (fun O2bath => epsKVol p.epsKMax O2bath beta)) ∧
     (∀ O2bath : ℝ, epsKVol p.epsKMax O2bath 20 = (1 / 2 : ℝ) * epsKNoVol p.epsKMax O2bath) ∧
     (∀ Voli0 Voli : ℝ, 0 < Voli0 →
       Voli / VoloRep 7 Voli0 Voli = 20 →
       VoloRep 7 Voli0 Voli / (Voli0 / 7) = 8 / 21) ∧
     (∀ O2bath : ℝ,
       epsKVol p.epsKMax O2bath 27 / epsKVol p.epsKMax O2bath 7 < 1 / 30)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Voli0 Voli Volo hVi hVo
    have hfac : Volo - VoloPubRHS Voli0 Voli Volo = (Voli - Voli0) * (Volo + Voli) / Voli := by
      unfold VoloPubRHS
      field_simp [hVi.ne', hVo.ne']
      ring
    refine ⟨hfac, ?_, ?_⟩
    · intro heq
      have h0 : (Voli - Voli0) * (Volo + Voli) / Voli = 0 := by linarith
      have hmul0 : (Voli - Voli0) * (Volo + Voli) = 0 := (div_eq_zero_iff.mp h0).resolve_right hVi.ne'
      have hsum : Volo + Voli ≠ 0 := by linarith
      have : Voli - Voli0 = 0 := (mul_eq_zero.mp hmul0).resolve_right hsum
      linarith
    · intro hgt heq
      have h0 : (Voli - Voli0) * (Volo + Voli) / Voli = 0 := by linarith
      have hpos : 0 < (Voli - Voli0) * (Volo + Voli) / Voli := by
        have h1 : 0 < Voli - Voli0 := sub_pos.mpr hgt
        have h2 : 0 < Volo + Voli := by linarith
        positivity
      linarith
  · intro Voli0 pio pii hV0
    refine ⟨by unfold VoliStar; norm_num, ?_⟩
    intro hle
    have hexp_le : Real.exp ((pio - pii) / 20) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp ((pio - pii) / 20) := Real.exp_pos _
    have hlo : Voli0 ≤ VoliStar Voli0 pio pii := by unfold VoliStar; nlinarith
    have hhi : VoliStar Voli0 pio pii < (11029 / 10000 : ℝ) * Voli0 := by unfold VoliStar; nlinarith
    refine ⟨hlo, hhi, ?_, ?_⟩
    · unfold dVoliDt; linarith
    · unfold dVoliDt; linarith
  · intro Voli0 Voli hV0
    dsimp only
    have hcons : Voli + VoloRep witnessNeuron.beta0 Voli0 Voli = Voli0 + Voli0 / witnessNeuron.beta0 := by
      unfold VoloRep witnessNeuron; ring
    refine ⟨hcons, ?_⟩
    intro hlo hhi
    have hVo0 : 0 < Voli0 / witnessNeuron.beta0 := by unfold witnessNeuron; linarith
    have hVolo_lo : (2797 / 10000 : ℝ) * (Voli0 / witnessNeuron.beta0) <
        VoloRep witnessNeuron.beta0 Voli0 Voli := by
      unfold VoloRep witnessNeuron; linarith
    have hVolo_hi : VoloRep witnessNeuron.beta0 Voli0 Voli ≤ Voli0 / witnessNeuron.beta0 := by
      unfold VoloRep witnessNeuron; linarith
    have hVolo_pos : 0 < VoloRep witnessNeuron.beta0 Voli0 Voli := by
      have : 0 < (2797 / 10000 : ℝ) * (Voli0 / witnessNeuron.beta0) := by positivity
      linarith
    have hb7 : witnessNeuron.beta0 = 7 := rfl
    refine ⟨hVolo_lo, hVolo_hi, ?_, ?_, ?_, ?_⟩
    · exact (one_le_div hVolo_pos).mpr hVolo_hi
    · rw [div_lt_iff₀ hVolo_pos]; linarith
    · rw [le_div_iff₀ hVolo_pos]; rw [hb7] at hVolo_hi ⊢; linarith
    · rw [div_lt_iff₀ hVolo_pos]; rw [hb7] at hVolo_lo ⊢; linarith
  · intro Voli0 pio pii hV0
    unfold VoliStar
    rw [mul_pos_iff_of_pos_left hV0]
    constructor
    · intro h
      have hexp : Real.exp ((pio - pii) / 20) < 11029 / 1029 := by linarith
      have hlt : (pio - pii) / 20 < Real.log (11029 / 1029 : ℝ) :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp
      linarith
    · intro h
      have hlt : (pio - pii) / 20 < Real.log (11029 / 1029 : ℝ) := by linarith
      have hexp : Real.exp ((pio - pii) / 20) < 11029 / 1029 :=
        (Real.lt_log_iff_exp_lt (by norm_num)).mp hlt
      linarith
  · have heps_no_pos : ∀ O2bath : ℝ, 0 < epsKNoVol p.epsKMax O2bath := by
      intro O2bath; unfold epsKNoVol; have := p.hepsKMax; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro O2bath b1 b2 hlt
      unfold epsKVol
      have he : Real.exp ((-20 + b1) / 2) < Real.exp ((-20 + b2) / 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hfrac : 1 / (1 + Real.exp ((-20 + b2) / 2)) < 1 / (1 + Real.exp ((-20 + b1) / 2)) :=
        one_div_lt_one_div_of_lt (by linarith [Real.exp_pos ((-20 + b1) / 2)]) (by linarith)
      exact mul_lt_mul_of_pos_right hfrac (heps_no_pos O2bath)
    · intro beta o1 o2 hlt
      unfold epsKVol epsKNoVol
      have hfac : 0 < 1 / (1 + Real.exp ((-20 + beta) / 2)) := by positivity
      have he : Real.exp (-(o2 - (5 / 2 : ℝ)) / (1 / 5 : ℝ)) <
          Real.exp (-(o1 - (5 / 2 : ℝ)) / (1 / 5 : ℝ)) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hq : p.epsKMax / (1 + Real.exp (-(o1 - (5 / 2 : ℝ)) / (1 / 5 : ℝ))) <
          p.epsKMax / (1 + Real.exp (-(o2 - (5 / 2 : ℝ)) / (1 / 5 : ℝ))) :=
        div_lt_div_of_pos_left p.hepsKMax
          (by linarith [Real.exp_pos (-(o2 - (5 / 2 : ℝ)) / (1 / 5 : ℝ))]) (by linarith)
      exact mul_lt_mul_of_pos_left hq hfac
    · intro O2bath
      unfold epsKVol
      norm_num
    · intro Voli0 Voli hV0 hrat
      have hne : VoloRep 7 Voli0 Voli ≠ 0 := by
        intro h0; rw [h0, div_zero] at hrat; norm_num at hrat
      have hVi_eq : Voli = 20 * VoloRep 7 Voli0 Voli := (div_eq_iff hne).mp hrat
      have hsum : Voli + VoloRep 7 Voli0 Voli = (8 / 7 : ℝ) * Voli0 := by
        unfold VoloRep; ring
      have hVolo_eq : VoloRep 7 Voli0 Voli = (8 / 147 : ℝ) * Voli0 := by linarith
      rw [hVolo_eq]
      field_simp [hV0.ne']
      norm_num
    · intro O2bath
      have hne : epsKNoVol p.epsKMax O2bath ≠ 0 := (heps_no_pos O2bath).ne'
      unfold epsKVol
      rw [mul_div_mul_right _ _ hne]
      have hd1 : 0 < 1 + Real.exp ((-20 + (27 : ℝ)) / 2) := by positivity
      have hd2 : 0 < 1 + Real.exp ((-20 + (7 : ℝ)) / 2) := by positivity
      have hsimpl : (1 / (1 + Real.exp ((-20 + (27 : ℝ)) / 2))) /
          (1 / (1 + Real.exp ((-20 + (7 : ℝ)) / 2))) =
          (1 + Real.exp (-(13 / 2 : ℝ))) / (1 + Real.exp (7 / 2 : ℝ)) := by
        have h1 : (-20 + (27 : ℝ)) / 2 = 7 / 2 := by norm_num
        have h2 : (-20 + (7 : ℝ)) / 2 = -(13 / 2 : ℝ) := by norm_num
        rw [h1, h2]
        field_simp [hd1.ne', hd2.ne']
      rw [hsimpl]
      have he_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have he_half := exp_half_gt
      have hexp35 : (329 / 10 : ℝ) < Real.exp (7 / 2 : ℝ) := by
        have hsplit : Real.exp (7 / 2 : ℝ) = (Real.exp 1) ^ 3 * Real.exp (1 / 2 : ℝ) := by
          rw [← exp_nat_mul_one 3, ← Real.exp_add]; norm_num
        rw [hsplit]
        have h3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        have hnum : (329 / 10 : ℝ) < (2.7182818283 : ℝ) ^ 3 * (164 / 100 : ℝ) := by norm_num
        have hprod : (2.7182818283 : ℝ) ^ 3 * (164 / 100 : ℝ) <
            (Real.exp 1) ^ 3 * Real.exp (1 / 2 : ℝ) :=
          mul_lt_mul'' h3 he_half (by norm_num) (by norm_num)
        linarith
      have hexp_neg65 : Real.exp (-(13 / 2 : ℝ)) < 1 / 100 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have h6 : Real.exp (6 : ℝ) ≤ Real.exp (13 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        have hp : (2.7182818283 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
          pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
        have h6eq : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by rw [← exp_nat_mul_one 6]; norm_num
        have hnum : (100 : ℝ) < (2.7182818283 : ℝ) ^ 6 := by norm_num
        linarith
      rw [div_lt_iff₀ (by positivity)]
      linarith

/-! ### Helper lemmas for Suite 7: Hypoxia-dependent pump & oxygen ODE Eq. (13) -/

private lemma rhoPump_bounds {rhoMax : ℝ} (hr : 0 < rhoMax) (O2 : ℝ) :
    0 < rhoPump rhoMax O2 ∧ rhoPump rhoMax O2 < rhoMax := by
  unfold rhoPump
  have he := Real.exp_pos ((20 - O2) / 3)
  exact ⟨div_pos hr (by linarith), (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩

private lemma rhoPump_strictMono {rhoMax : ℝ} (hr : 0 < rhoMax) :
    StrictMono (rhoPump rhoMax) := by
  intro x y hxy
  unfold rhoPump
  have he : Real.exp ((20 - y) / 3) < Real.exp ((20 - x) / 3) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact div_lt_div_of_pos_left hr (by linarith [Real.exp_pos ((20 - y) / 3)]) (by linarith)

private lemma pump_sum_bounds {rhoMax : ℝ} (hr : 0 < rhoMax) (O2 Nai Nagi Ko : ℝ) :
    0 < IpumpFn rhoMax O2 Nai Ko ∧
    IpumpFn rhoMax O2 Nai Ko < rhoPump rhoMax O2 ∧
    0 < IgliapumpFn rhoMax O2 Nagi Ko ∧
    IgliapumpFn rhoMax O2 Nagi Ko < (1 / 3 : ℝ) * rhoPump rhoMax O2 := by
  have hrp := (rhoPump_bounds hr O2).1
  have h1 : 1 < 1 + Real.exp ((25 - Nai) / 3) := by linarith [Real.exp_pos ((25 - Nai) / 3)]
  have h2 : 1 < 1 + Real.exp ((25 - Nagi) / 3) := by linarith [Real.exp_pos ((25 - Nagi) / 3)]
  have h3 : 1 < 1 + Real.exp ((7 / 2 : ℝ) - Ko) := by linarith [Real.exp_pos ((7 / 2 : ℝ) - Ko)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IpumpFn; positivity
  · unfold IpumpFn
    have ha : rhoPump rhoMax O2 / (1 + Real.exp ((25 - Nai) / 3)) < rhoPump rhoMax O2 :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hb : 1 / (1 + Real.exp ((7 / 2 : ℝ) - Ko)) < 1 :=
      (div_lt_one (by linarith)).mpr h3
    have ha_pos : 0 < rhoPump rhoMax O2 / (1 + Real.exp ((25 - Nai) / 3)) := by positivity
    nlinarith
  · unfold IgliapumpFn; positivity
  · unfold IgliapumpFn
    have ha : rhoPump rhoMax O2 / (1 + Real.exp ((25 - Nagi) / 3)) < rhoPump rhoMax O2 :=
      (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
    have hb : 1 / (1 + Real.exp ((7 / 2 : ℝ) - Ko)) < 1 :=
      (div_lt_one (by linarith)).mpr h3
    have ha_pos : 0 < rhoPump rhoMax O2 / (1 + Real.exp ((25 - Nagi) / 3)) := by positivity
    nlinarith

/-! ### Suite 7: Hypoxia-dependent Na+/K+-ATPase pump & unique oxygen equilibrium (Eqs. 9-13) -/

/-- **Theorem Suite 7 (Eqs. 9-13 Hypoxia-Dependent Pump & Unique Oxygen Equilibrium)**:
    (1) **Pump & glial sigmoidal bounds and strict monotonicity**:
        `0 < rhoPump < rhoMax` with `rhoPump rhoMax 20 = rhoMax / 2`,
        `0 < IpumpFn + IgliapumpFn < (4/3) rhoPump < (4/3) rhoMax`, `IpumpFn` is strictly
        increasing in `O2`, `Nai`, and `Ko`, and `0 < IgliaFn < GgliaMax`;
    (2) **Global existence, uniqueness & `epsO`-contraction of tissue oxygen equilibrium (Eq. 13)**:
        for any fixed `(Nai, Nagi, Ko)`, `O2 ↦ dO2dt ... O2` satisfies the strict contraction
        inequality `f(x2) - f(x1) <= -epsO (x2 - x1)` for `x1 <= x2`, and admits a UNIQUE
        global equilibrium `O2* ∈ ℝ` solving `dO2dt = 0`, enclosed in
        `(O2bath - (4/3) alphaO2 rhoMax / epsO, O2bath)`;
    (3) **Strict positivity & Table 2 normoxic floor (`18 < O2* < 32`)**:
        whenever `(4/3) alphaO2 rhoPump rhoMax 0 < epsO O2bath`, the equilibrium satisfies
        `0 < O2* < O2bath` with `[0, O2bath]` inward-pointing; and at Table 2's normoxic
        parameters (`O2bath = 32, alpha = 5.3, rhoMax = 0.8, epsO = 0.17`), `18 < O2* < 32`
        holds unconditionally for ALL neuronal ionic states `(Nai, Ko)`;
    (4) **SD metabolic-demand & hypoxia comparative statics**: raising `[K^+]_o` or `[Na^+]_i`
        (during SD) strictly lowers `O2*`, and lowering `[O_2]_{bath}` (hypoxia) strictly
        lowers `O2*` and impairs Na+/K+-ATPase pumping. -/
theorem solution_hypoxia_pump_and_unique_oxygen_equilibrium
    (p : NeuronParams) :
    ((∀ O2 : ℝ, 0 < rhoPump p.rhoMax O2 ∧ rhoPump p.rhoMax O2 < p.rhoMax) ∧
     rhoPump p.rhoMax 20 = p.rhoMax / 2 ∧
     (∀ Nai Ko : ℝ, StrictMono (fun O2 => IpumpFn p.rhoMax O2 Nai Ko)) ∧
     (∀ O2 Ko : ℝ, StrictMono (fun Nai => IpumpFn p.rhoMax O2 Nai Ko)) ∧
     (∀ O2 Nai : ℝ, StrictMono (fun Ko => IpumpFn p.rhoMax O2 Nai Ko)) ∧
     (∀ O2bath Ko : ℝ, 0 < IgliaFn p.GgliaMax O2bath Ko ∧ IgliaFn p.GgliaMax O2bath Ko < p.GgliaMax)) ∧
    (∀ Nai Nagi Ko : ℝ,
      (∀ x1 x2 : ℝ, x1 ≤ x2 →
        dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko x2 -
          dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko x1 ≤ -p.epsO * (x2 - x1)) ∧
      ∃! O2star : ℝ, dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko O2star = 0 ∧
        p.O2bath - (4 / 3 : ℝ) * p.alphaO2 * p.rhoMax / p.epsO < O2star ∧
        O2star < p.O2bath) ∧
    (∀ Nai Nagi Ko : ℝ,
      (4 / 3 : ℝ) * p.alphaO2 * rhoPump p.rhoMax 0 < p.epsO * p.O2bath →
      0 < dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko 0 ∧
      dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko p.O2bath < 0 ∧
      ∀ O2star : ℝ, dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko O2star = 0 →
        0 < O2star ∧ O2star < p.O2bath) ∧
    (∀ Nai Ko O2star : ℝ,
      dO2dt witnessNeuron.rhoMax witnessNeuron.alphaO2 witnessNeuron.epsO witnessNeuron.O2bath
        witnessNeuron.Nagi Nai Ko O2star = 0 →
      18 < O2star ∧ O2star < 32) ∧
    (∀ Nai1 Nai2 Nagi Ko1 Ko2 O2b1 O2b2 O2s1 O2s2 : ℝ,
      dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai1 Ko1 O2s1 = 0 →
      dO2dt p.rhoMax p.alphaO2 p.epsO O2b2 Nagi Nai2 Ko2 O2s2 = 0 →
      ((O2b1 = O2b2 ∧ Nai1 = Nai2 ∧ Ko1 < Ko2 → O2s2 < O2s1) ∧
       (O2b1 = O2b2 ∧ Ko1 = Ko2 ∧ Nai1 < Nai2 → O2s2 < O2s1) ∧
       (Nai1 = Nai2 ∧ Ko1 = Ko2 ∧ O2b2 < O2b1 → O2s2 < O2s1))) := by
  have hIp_mono_O2 : ∀ Nai Ko : ℝ, StrictMono (fun O2 => IpumpFn p.rhoMax O2 Nai Ko) := by
    intro Nai Ko x y hxy
    unfold IpumpFn
    have h1 : rhoPump p.rhoMax x < rhoPump p.rhoMax y := rhoPump_strictMono p.hrhoMax hxy
    have h2 : rhoPump p.rhoMax x / (1 + Real.exp ((25 - Nai) / 3)) <
        rhoPump p.rhoMax y / (1 + Real.exp ((25 - Nai) / 3)) :=
      div_lt_div_of_pos_right h1 (by positivity)
    exact mul_lt_mul_of_pos_right h2 (by positivity)
  have hIgp_mono_O2 : ∀ Nagi Ko : ℝ, StrictMono (fun O2 => IgliapumpFn p.rhoMax O2 Nagi Ko) := by
    intro Nagi Ko x y hxy
    unfold IgliapumpFn
    have h1 : rhoPump p.rhoMax x < rhoPump p.rhoMax y := rhoPump_strictMono p.hrhoMax hxy
    have h2 : rhoPump p.rhoMax x / (1 + Real.exp ((25 - Nagi) / 3)) <
        rhoPump p.rhoMax y / (1 + Real.exp ((25 - Nagi) / 3)) :=
      div_lt_div_of_pos_right h1 (by positivity)
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h2 (by norm_num)) (by positivity)
  have hf_contr : ∀ O2b Nagi Nai Ko x1 x2 : ℝ, x1 ≤ x2 →
      dO2dt p.rhoMax p.alphaO2 p.epsO O2b Nagi Nai Ko x2 -
        dO2dt p.rhoMax p.alphaO2 p.epsO O2b Nagi Nai Ko x1 ≤ -p.epsO * (x2 - x1) := by
    intro O2b Nagi Nai Ko x1 x2 hle
    have h1 : IpumpFn p.rhoMax x1 Nai Ko ≤ IpumpFn p.rhoMax x2 Nai Ko :=
      (hIp_mono_O2 Nai Ko).monotone hle
    have h2 : IgliapumpFn p.rhoMax x1 Nagi Ko ≤ IgliapumpFn p.rhoMax x2 Nagi Ko :=
      (hIgp_mono_O2 Nagi Ko).monotone hle
    unfold dO2dt
    have ha := p.halphaO2.le
    nlinarith
  have hf_anti : ∀ O2b Nagi Nai Ko : ℝ,
      StrictAnti (fun O2 => dO2dt p.rhoMax p.alphaO2 p.epsO O2b Nagi Nai Ko O2) := by
    intro O2b Nagi Nai Ko x1 x2 hlt
    have h := hf_contr O2b Nagi Nai Ko x1 x2 hlt.le
    have he := p.hepsO
    nlinarith
  have hf_cont : ∀ O2b Nagi Nai Ko : ℝ,
      Continuous (fun O2 => dO2dt p.rhoMax p.alphaO2 p.epsO O2b Nagi Nai Ko O2) := by
    intro O2b Nagi Nai Ko
    have hrho : Continuous (fun O2 => rhoPump p.rhoMax O2) := by
      unfold rhoPump
      exact continuous_const.div
        (continuous_const.add (Real.continuous_exp.comp ((continuous_const.sub continuous_id).div_const 3)))
        (fun x => by positivity)
    unfold dO2dt IpumpFn IgliapumpFn
    exact (continuous_const.mul ((hrho.div_const _).mul continuous_const |>.add
      ((continuous_const.mul (hrho.div_const _)).mul continuous_const))).add
      (continuous_const.mul (continuous_const.sub continuous_id))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun O2 => rhoPump_bounds p.hrhoMax O2, ?_, hIp_mono_O2, ?_, ?_, ?_⟩
    · unfold rhoPump; norm_num
    · intro O2 Ko n1 n2 hlt
      unfold IpumpFn
      have he : Real.exp ((25 - n2) / 3) < Real.exp ((25 - n1) / 3) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hrp := (rhoPump_bounds p.hrhoMax O2).1
      have hq : rhoPump p.rhoMax O2 / (1 + Real.exp ((25 - n1) / 3)) <
          rhoPump p.rhoMax O2 / (1 + Real.exp ((25 - n2) / 3)) :=
        div_lt_div_of_pos_left hrp (by positivity) (by linarith)
      exact mul_lt_mul_of_pos_right hq (by positivity)
    · intro O2 Nai k1 k2 hlt
      unfold IpumpFn
      have he : Real.exp ((7 / 2 : ℝ) - k2) < Real.exp ((7 / 2 : ℝ) - k1) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hrp := (rhoPump_bounds p.hrhoMax O2).1
      have hq : 1 / (1 + Real.exp ((7 / 2 : ℝ) - k1)) < 1 / (1 + Real.exp ((7 / 2 : ℝ) - k2)) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact mul_lt_mul_of_pos_left hq (by positivity)
    · intro O2bath Ko
      unfold IgliaFn GgliaFn
      have hG := p.hGgliaMax
      have he1 := Real.exp_pos (-(O2bath - (5 / 2 : ℝ)) / (1 / 5 : ℝ))
      have he2 := Real.exp_pos ((18 - Ko) / (5 / 2 : ℝ))
      constructor
      · positivity
      · have h1 : p.GgliaMax / (1 + Real.exp (-(O2bath - (5 / 2 : ℝ)) / (1 / 5 : ℝ))) < p.GgliaMax :=
          (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
        exact (div_lt_iff₀ (by linarith)).mpr (by nlinarith)
  · intro Nai Nagi Ko
    refine ⟨hf_contr p.O2bath Nagi Nai Ko, ?_⟩
    set aLo := p.O2bath - (4 / 3 : ℝ) * p.alphaO2 * p.rhoMax / p.epsO with haLo_def
    have haLo_lt : aLo < p.O2bath := by
      have : 0 < (4 / 3 : ℝ) * p.alphaO2 * p.rhoMax / p.epsO := by
        have := p.halphaO2; have := p.hrhoMax; have := p.hepsO; positivity
      linarith
    have hfa_pos : 0 < dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko aLo := by
      unfold dO2dt
      have hb := pump_sum_bounds p.hrhoMax aLo Nai Nagi Ko
      have hrm := (rhoPump_bounds p.hrhoMax aLo).2
      have hsum : IpumpFn p.rhoMax aLo Nai Ko + IgliapumpFn p.rhoMax aLo Nagi Ko <
          (4 / 3 : ℝ) * p.rhoMax := by linarith
      have hdiff : p.epsO * (p.O2bath - aLo) = (4 / 3 : ℝ) * p.alphaO2 * p.rhoMax := by
        rw [haLo_def]; field_simp [p.hepsO.ne']; ring
      rw [hdiff]
      nlinarith [p.halphaO2]
    have hfb_neg : dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko p.O2bath < 0 := by
      unfold dO2dt
      have hb := pump_sum_bounds p.hrhoMax p.O2bath Nai Nagi Ko
      simp only [sub_self, mul_zero, add_zero]
      nlinarith [p.halphaO2]
    have h0mem : (0 : ℝ) ∈ Set.Icc (dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko p.O2bath)
        (dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko aLo) := ⟨hfb_neg.le, hfa_pos.le⟩
    obtain ⟨O2star, hmem, hroot⟩ :=
      intermediate_value_Icc' haLo_lt.le (hf_cont p.O2bath Nagi Nai Ko).continuousOn h0mem
    have hlo_lt : aLo < O2star := by
      rcases eq_or_lt_of_le hmem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hhi_lt : O2star < p.O2bath := by
      rcases eq_or_lt_of_le hmem.2 with rfl | hlt
      · linarith
      · exact hlt
    refine ⟨O2star, ⟨hroot, hlo_lt, hhi_lt⟩, ?_⟩
    intro y ⟨hy, _, _⟩
    exact (hf_anti p.O2bath Nagi Nai Ko).injective (by linarith)
  · intro Nai Nagi Ko hcond
    have hf0 : 0 < dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko 0 := by
      unfold dO2dt
      have hb := pump_sum_bounds p.hrhoMax 0 Nai Nagi Ko
      have hsum : IpumpFn p.rhoMax 0 Nai Ko + IgliapumpFn p.rhoMax 0 Nagi Ko <
          (4 / 3 : ℝ) * rhoPump p.rhoMax 0 := by linarith
      simp only [sub_zero]
      nlinarith [p.halphaO2]
    have hfb : dO2dt p.rhoMax p.alphaO2 p.epsO p.O2bath Nagi Nai Ko p.O2bath < 0 := by
      unfold dO2dt
      have hb := pump_sum_bounds p.hrhoMax p.O2bath Nai Nagi Ko
      simp only [sub_self, mul_zero, add_zero]
      nlinarith [p.halphaO2]
    refine ⟨hf0, hfb, ?_⟩
    intro O2star hroot
    constructor
    · by_contra hle; push Not at hle
      have hge := (hf_anti p.O2bath Nagi Nai Ko).antitone hle
      linarith
    · by_contra hge; push Not at hge
      have hle := (hf_anti p.O2bath Nagi Nai Ko).antitone hge
      linarith
  · intro Nai Ko O2star hroot
    -- Prove f(18) > 0 via add_one_le_exp on 2/3, and f(32) < 0
    have hf18 : 0 < dO2dt witnessNeuron.rhoMax witnessNeuron.alphaO2 witnessNeuron.epsO
        witnessNeuron.O2bath witnessNeuron.Nagi Nai Ko 18 := by
      have hb := pump_sum_bounds witnessNeuron.hrhoMax 18 Nai witnessNeuron.Nagi Ko
      have hsum : IpumpFn witnessNeuron.rhoMax 18 Nai Ko +
          IgliapumpFn witnessNeuron.rhoMax 18 witnessNeuron.Nagi Ko <
          (4 / 3 : ℝ) * rhoPump witnessNeuron.rhoMax 18 := by linarith
      have hexp : (5 / 3 : ℝ) ≤ Real.exp ((20 - (18 : ℝ)) / 3) := by
        have := Real.add_one_le_exp ((20 - (18 : ℝ)) / 3)
        linarith
      have hrho18 : rhoPump witnessNeuron.rhoMax 18 ≤ 3 / 10 := by
        unfold rhoPump witnessNeuron
        rw [div_le_iff₀ (by positivity)]
        linarith
      unfold dO2dt
      have ha : witnessNeuron.alphaO2 = 53 / 10 := rfl
      have he : witnessNeuron.epsO = 17 / 100 := rfl
      have ho : witnessNeuron.O2bath = 32 := rfl
      rw [ha, he, ho]
      nlinarith
    have hf32 : dO2dt witnessNeuron.rhoMax witnessNeuron.alphaO2 witnessNeuron.epsO
        witnessNeuron.O2bath witnessNeuron.Nagi Nai Ko 32 < 0 := by
      have hb := pump_sum_bounds witnessNeuron.hrhoMax 32 Nai witnessNeuron.Nagi Ko
      unfold dO2dt
      have ha : witnessNeuron.alphaO2 = 53 / 10 := rfl
      have he : witnessNeuron.epsO = 17 / 100 := rfl
      have ho : witnessNeuron.O2bath = 32 := rfl
      rw [ha, he, ho]
      nlinarith
    have hanti_w : StrictAnti (fun O2 =>
        dO2dt witnessNeuron.rhoMax witnessNeuron.alphaO2 witnessNeuron.epsO witnessNeuron.O2bath
          witnessNeuron.Nagi Nai Ko O2) := by
      intro x1 x2 hlt
      have h1 : IpumpFn witnessNeuron.rhoMax x1 Nai Ko ≤ IpumpFn witnessNeuron.rhoMax x2 Nai Ko := by
        unfold IpumpFn
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (rhoPump_strictMono witnessNeuron.hrhoMax hlt).le (by positivity))
          (by positivity)
      have h2 : IgliapumpFn witnessNeuron.rhoMax x1 witnessNeuron.Nagi Ko ≤
          IgliapumpFn witnessNeuron.rhoMax x2 witnessNeuron.Nagi Ko := by
        unfold IgliapumpFn
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (rhoPump_strictMono witnessNeuron.hrhoMax hlt).le (by positivity))
            (by norm_num))
          (by positivity)
      unfold dO2dt
      have ha := witnessNeuron.halphaO2.le
      have he := witnessNeuron.hepsO
      nlinarith
    constructor
    · by_contra hle; push Not at hle
      have hge := hanti_w.antitone hle
      linarith
    · by_contra hge; push Not at hge
      have hle := hanti_w.antitone hge
      linarith
  · intro Nai1 Nai2 Nagi Ko1 Ko2 O2b1 O2b2 O2s1 O2s2 hr1 hr2
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨rfl, rfl, hKo⟩
      have hlt : dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai1 Ko2 O2s1 <
          dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai1 Ko1 O2s1 := by
        unfold dO2dt
        have he : Real.exp ((7 / 2 : ℝ) - Ko2) < Real.exp ((7 / 2 : ℝ) - Ko1) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hq : 1 / (1 + Real.exp ((7 / 2 : ℝ) - Ko1)) <
            1 / (1 + Real.exp ((7 / 2 : ℝ) - Ko2)) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hrp := (rhoPump_bounds p.hrhoMax O2s1).1
        have hp1 : IpumpFn p.rhoMax O2s1 Nai1 Ko1 < IpumpFn p.rhoMax O2s1 Nai1 Ko2 := by
          unfold IpumpFn; exact mul_lt_mul_of_pos_left hq (by positivity)
        have hp2 : IgliapumpFn p.rhoMax O2s1 Nagi Ko1 < IgliapumpFn p.rhoMax O2s1 Nagi Ko2 := by
          unfold IgliapumpFn; exact mul_lt_mul_of_pos_left hq (by positivity)
        nlinarith [p.halphaO2]
      by_contra hle; push Not at hle
      have hge := (hf_anti O2b1 Nagi Nai1 Ko2).antitone hle
      linarith
    · rintro ⟨rfl, rfl, hNa⟩
      have hlt : dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai2 Ko1 O2s1 <
          dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai1 Ko1 O2s1 := by
        unfold dO2dt
        have he : Real.exp ((25 - Nai2) / 3) < Real.exp ((25 - Nai1) / 3) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hrp := (rhoPump_bounds p.hrhoMax O2s1).1
        have hp1 : IpumpFn p.rhoMax O2s1 Nai1 Ko1 < IpumpFn p.rhoMax O2s1 Nai2 Ko1 := by
          unfold IpumpFn
          exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hrp (by positivity) (by linarith))
            (by positivity)
        nlinarith [p.halphaO2]
      by_contra hle; push Not at hle
      have hge := (hf_anti O2b1 Nagi Nai2 Ko1).antitone hle
      linarith
    · rintro ⟨rfl, rfl, hO2b⟩
      have hlt : dO2dt p.rhoMax p.alphaO2 p.epsO O2b2 Nagi Nai1 Ko1 O2s1 <
          dO2dt p.rhoMax p.alphaO2 p.epsO O2b1 Nagi Nai1 Ko1 O2s1 := by
        unfold dO2dt
        nlinarith [p.hepsO]
      by_contra hle; push Not at hle
      have hge := (hf_anti O2b2 Nagi Nai1 Ko1).antitone hle
      linarith

end

end BioProblems.ExtracellularShrinkageAbetaKinetics
