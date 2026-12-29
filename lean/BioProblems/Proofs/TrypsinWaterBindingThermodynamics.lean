import BioProblems.Statements.TrypsinWaterBindingThermodynamics

/-!
# Formal Proofs for Water-Mediated Protein-Ligand Binding Thermodynamics in Trypsin Complexes

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering binding and water-displacement thermodynamics, proton linkage / displacement ITC /
metadynamics barrier kinetics / solvent autocorrelation (`Eqs. 1-3`), two-temperature Boltzmann
double-well / H-D neutron contrast / guanidino pyramidalization / SHELXL refinement, complete
`Table 1` and residence-time quantitative audit, and 5 verbatim published errata audited
directly against `PMC6120877.xml` for Schiebel et al. (2018, *Nature Communications* 9, 3559).
-/

namespace BioProblems.TrypsinWaterBindingThermodynamics

noncomputable section

open Finset

/-! ### Elementary Calculus Bounds on `exp` and `log` -/

private lemma one_add_cubic_le_exp {t : ℝ} (ht : 0 ≤ t) :
    1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
  have h := Real.sum_le_exp_of_nonneg ht 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma one_sub_cubic_le_exp_neg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have habs : |-t| ≤ 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have h := Real.exp_bound habs (n := 5) (by norm_num)
  have hlo := (abs_le.mp h).1
  rw [abs_neg, abs_of_nonneg ht0] at hlo
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hlo
  norm_num at hlo
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have hrem : 0 ≤ t ^ 4 / 24 - t ^ 5 * (6 / 600) := by
    have : t ^ 4 / 24 - t ^ 5 * (6 / 600) = t ^ 4 * (1 / 24 - t / 100) := by ring
    rw [this]
    exact mul_nonneg ht4 (by linarith)
  linarith

private lemma log_lt_of_cubic_pos {x a : ℝ} {n : ℕ}
    (hx : 0 < x) (ha : 0 ≤ a) (hn : 0 < n)
    (hpoly : x < (1 + (a / n) + (a / n) ^ 2 / 2 + (a / n) ^ 3 / 6) ^ n) :
    Real.log x < a := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 ≤ a / (n : ℝ) := div_nonneg ha (le_of_lt hnR)
  have hbase : 0 ≤ 1 + (a / n) + (a / n) ^ 2 / 2 + (a / n) ^ 3 / 6 := by positivity
  have hstep : (1 + (a / n) + (a / n) ^ 2 / 2 + (a / n) ^ 3 / 6) ^ n ≤
      (Real.exp (a / n)) ^ n :=
    pow_le_pow_left₀ hbase (one_add_cubic_le_exp ht) n
  have hexp : (Real.exp (a / n)) ^ n = Real.exp a := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hnR]
  have hlt : x < Real.exp a := lt_of_lt_of_le hpoly (hexp ▸ hstep)
  have := Real.log_lt_log hx hlt
  rwa [Real.log_exp] at this

private lemma log_gt_of_cubic_neg {x a : ℝ} {n : ℕ}
    (hx : 0 < x) (ha : 0 ≤ a) (hn : 0 < n) (hle1 : a / n ≤ 1)
    (hbase : 0 ≤ 1 - (a / n) + (a / n) ^ 2 / 2 - (a / n) ^ 3 / 6)
    (hpoly : x⁻¹ < (1 - (a / n) + (a / n) ^ 2 / 2 - (a / n) ^ 3 / 6) ^ n) :
    a < Real.log x := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 ≤ a / (n : ℝ) := div_nonneg ha (le_of_lt hnR)
  have hstep : (1 - (a / n) + (a / n) ^ 2 / 2 - (a / n) ^ 3 / 6) ^ n ≤
      (Real.exp (-(a / n))) ^ n :=
    pow_le_pow_left₀ hbase (one_sub_cubic_le_exp_neg ht hle1) n
  have hexp : (Real.exp (-(a / n))) ^ n = Real.exp (-a) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [ne_of_gt hnR]
  have hlt : x⁻¹ < Real.exp (-a) := lt_of_lt_of_le hpoly (hexp ▸ hstep)
  rw [Real.exp_neg] at hlt
  have hlt' : Real.exp a < x := (inv_lt_inv₀ hx (Real.exp_pos a)).mp hlt
  have := Real.log_lt_log (Real.exp_pos a) hlt'
  rwa [Real.log_exp] at this

/-! ### Suite 1: Core Binding, Selectivity Inversion, Competitive Kinetics & Water Displacement -/

theorem solution_binding_and_water_displacement_thermodynamics :
    -- (1) Unit-invariant relative free energy and exact affinity sign law
    (∀ RT C0 K1 K2 : ℝ, 0 < RT → 0 < C0 → 0 < K1 → 0 < K2 →
      relDeltaG RT C0 K1 K2 = RT * Real.log (K1 / K2) ∧
      (0 < relDeltaG RT C0 K1 K2 ↔ K2 < K1)) ∧
    -- (2) Trypsin/Thrombin x AP/Bz double-selectivity box identity
    (∀ RT C0 K_ta K_tb K_ha K_hb : ℝ, 0 < C0 → 0 < K_ta → 0 < K_tb → 0 < K_ha → 0 < K_hb →
      relDeltaG RT C0 K_ta K_tb - relDeltaG RT C0 K_ha K_hb =
        RT * Real.log ((K_ta * K_hb) / (K_tb * K_ha))) ∧
    -- (3) Competitive Michaelis-Menten monotonicity and exact Cheng-Prusoff IC50 (Par41)
    (∀ Vmax Km Ki S I1 I2 : ℝ, 0 < Vmax → 0 < Km → 0 < Ki → 0 < S → 0 ≤ I1 → I1 < I2 →
      compVelocity Vmax Km Ki S I2 < compVelocity Vmax Km Ki S I1) ∧
    (∀ Vmax Km Ki S : ℝ, 0 < Vmax → 0 < Km → 0 < Ki → 0 < S →
      compVelocity Vmax Km Ki S (Ki * (1 + S / Km)) = compVelocity Vmax Km Ki S 0 / 2 ∧
      Ki < Ki * (1 + S / Km)) ∧
    -- (4) Water displacement enthalpy gain and W1 rotational trapping entropy bounds (Par10, Par18, Par24)
    (∀ Hbulk Hsite T Sbulk Ssite : ℝ, 0 < T →
      (Hbulk < Hsite → Ssite ≤ Sbulk → waterDispDG Hbulk Hsite T Sbulk Ssite < 0)) ∧
    (∀ RT p : ℝ, 0 < RT → 0 < p → p < 1 →
      0 < trapFreeEnergy RT p ∧
      trapFreeEnergy RT p ≤ RT * Real.log 2 ∧
      trapFreeEnergy RT (1 / 2) = RT * Real.log 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro RT C0 K1 K2 hRT hC0 h1 h2
    have heq : relDeltaG RT C0 K1 K2 = RT * Real.log (K1 / K2) := by
      unfold relDeltaG deltaGFromK
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt hC0),
          Real.log_div (ne_of_gt h2) (ne_of_gt hC0),
          Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    constructor
    · intro hpos
      have hl : 0 < Real.log (K1 / K2) := by nlinarith
      exact (one_lt_div h2).mp ((Real.log_pos_iff (by positivity)).mp hl)
    · intro hlt
      exact mul_pos hRT (Real.log_pos ((one_lt_div h2).mpr hlt))
  · intro RT C0 K_ta K_tb K_ha K_hb hC0 h1 h2 h3 h4
    unfold relDeltaG deltaGFromK
    rw [Real.log_div (ne_of_gt h1) (ne_of_gt hC0),
        Real.log_div (ne_of_gt h2) (ne_of_gt hC0),
        Real.log_div (ne_of_gt h3) (ne_of_gt hC0),
        Real.log_div (ne_of_gt h4) (ne_of_gt hC0),
        Real.log_div (ne_of_gt (mul_pos h1 h4)) (ne_of_gt (mul_pos h2 h3)),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h4),
        Real.log_mul (ne_of_gt h2) (ne_of_gt h3)]
    ring
  · intro Vmax Km Ki S I1 I2 hV hKm hKi hS hI1 hlt
    unfold compVelocity
    have hnum : 0 < Vmax * S := mul_pos hV hS
    have hd1 : 0 < Km * (1 + I1 / Ki) + S := by
      have : 0 ≤ I1 / Ki := div_nonneg hI1 (le_of_lt hKi)
      nlinarith
    have hdlt : Km * (1 + I1 / Ki) + S < Km * (1 + I2 / Ki) + S := by
      have : I1 / Ki < I2 / Ki := div_lt_div_of_pos_right hlt hKi
      nlinarith
    exact div_lt_div_of_pos_left hnum hd1 hdlt
  · intro Vmax Km Ki S hV hKm hKi hS
    refine ⟨?_, ?_⟩
    · unfold compVelocity
      have hKm0 : Km ≠ 0 := ne_of_gt hKm
      have hKi0 : Ki ≠ 0 := ne_of_gt hKi
      have hd0 : Km + S ≠ 0 := ne_of_gt (by linarith)
      field_simp [hKm0, hKi0, hd0]
      ring
    · have : 0 < S / Km := div_pos hS hKm
      nlinarith
  · intro Hbulk Hsite T Sbulk Ssite hT hH hS
    unfold waterDispDG
    nlinarith
  · intro RT p hRT hp0 hp1
    have h1p : 0 < 1 - p := by linarith
    have hpos : 0 < trapFreeEnergy RT p := by
      unfold trapFreeEnergy
      have hl1 : Real.log p < 0 := Real.log_neg hp0 hp1
      have hl2 : Real.log (1 - p) < 0 := Real.log_neg h1p (by linarith)
      have hm1 : p * Real.log p < 0 := mul_neg_of_pos_of_neg hp0 hl1
      have hm2 : (1 - p) * Real.log (1 - p) < 0 := mul_neg_of_pos_of_neg h1p hl2
      nlinarith
    have hle : trapFreeEnergy RT p ≤ RT * Real.log 2 := by
      unfold trapFreeEnergy
      have hsub : -(p * Real.log p + (1 - p) * Real.log (1 - p)) - Real.log 2 ≤ 0 := by
        have hrew : -(p * Real.log p + (1 - p) * Real.log (1 - p)) - Real.log 2 =
            p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) := by
          rw [Real.log_div one_ne_zero (ne_of_gt (by positivity : 0 < 2 * p)),
              Real.log_div one_ne_zero (ne_of_gt (by positivity : 0 < 2 * (1 - p))),
              Real.log_one, Real.log_mul two_ne_zero (ne_of_gt hp0),
              Real.log_mul two_ne_zero (ne_of_gt h1p)]
          ring
        rw [hrew]
        have hb1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hb2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hm1 : p * Real.log (1 / (2 * p)) ≤ p * (1 / (2 * p) - 1) :=
          mul_le_mul_of_nonneg_left hb1 (le_of_lt hp0)
        have hm2 : (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
          mul_le_mul_of_nonneg_left hb2 (le_of_lt h1p)
        have hsum : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
          field_simp [ne_of_gt hp0, ne_of_gt h1p]
          ring
        linarith
      nlinarith
    have hhalf : trapFreeEnergy RT (1 / 2) = RT * Real.log 2 := by
      unfold trapFreeEnergy
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, one_div, Real.log_inv]
      ring
    exact ⟨hpos, hle, hhalf⟩

/-! ### Suite 2: Proton Linkage, Displacement ITC, Metadynamics Kinetics & Solvent Autocorrelation -/

theorem solution_proton_linkage_kinetics_and_solvent_autocorrelation :
    -- (1) Three-buffer ITC proton-linkage exact recovery and buffer independence (Par43)
    (∀ dHbind dnH dHion1 dHion2 : ℝ, dHion1 ≠ dHion2 →
      (observedEnthalpy dHbind dnH dHion1 - observedEnthalpy dHbind dnH dHion2) /
          (dHion1 - dHion2) = dnH ∧
      observedEnthalpy dHbind dnH dHion1 - dnH * dHion1 = dHbind) ∧
    (∀ dHbind dHion1 dHion2 : ℝ,
      observedEnthalpy dHbind 0 dHion1 = observedEnthalpy dHbind 0 dHion2) ∧
    -- (2) Displacement ITC & Wiseman c-value criterion on Trypsin (Par43-Par44)
    (∀ KdS B KdW : ℝ, 0 < KdS → 0 < B → 0 < KdW → KdS < dispApparentKd KdS B KdW) ∧
    (wisemanC 1 125 (table1Data .kdDirectITC .amidinopiperidine .trypsin).mean < 1 ∧
      6 < wisemanC 1 125 (table1Data .kdDirectITC .benzamidine .trypsin).mean ∧
      89 / 100 < fracBound 170 (table1Data .kdDirectITC .benzamidine .trypsin).mean ∧
      87 / 100 < fracBound 990 (table1Data .kdDirectITC .amidinopiperidine .trypsin).mean) ∧
    -- (3) Eyring detailed balance and exact FES barrier-to-affinity closure (Par19-Par20, Fig. 5)
    (∀ kappa RT dGon dGoff : ℝ, 0 < kappa → 0 < RT →
      eyringRate kappa RT dGoff / eyringRate kappa RT dGon =
        Real.exp (fesDeltaG dGon dGoff / RT)) ∧
    (fesDeltaG fesBenzamidine.dGon fesBenzamidine.dGoff = -191 / 10 ∧
      fesDeltaG fesAmidinopiperidine.dGon fesAmidinopiperidine.dGoff = -131 / 10 ∧
      fesDeltaG fesAmidinopiperidine.dGon fesAmidinopiperidine.dGoff -
        fesDeltaG fesBenzamidine.dGon fesBenzamidine.dGoff = 6 ∧
      (fesBenzamidine.dGoff - fesAmidinopiperidine.dGoff) -
        (fesBenzamidine.dGon - fesAmidinopiperidine.dGon) = 6 ∧
      fesBenzamidine.dGon - fesAmidinopiperidine.dGon <
        fesBenzamidine.dGoff - fesAmidinopiperidine.dGoff) ∧
    -- (4) Discrete water survival autocorrelation: idempotence, monotonicity, rotational domination (Eqs. 1, 3)
    (∀ (b : ℕ → ℕ → ℝ) (j t' t : ℕ),
      (∀ s, b j s = 0 ∨ b j s = 1) →
      b j t' * survProd b j t' t = survProd b j t' t) ∧
    (∀ (NW Nf : ℕ) (b : ℕ → ℕ → ℝ) (t : ℕ),
      (∀ j s, b j s = 0 ∨ b j s = 1) →
      0 ≤ cTransCorr NW Nf b (t + 1) ∧ cTransCorr NW Nf b (t + 1) ≤ cTransCorr NW Nf b t) ∧
    (∀ (NW Nf : ℕ) (b : ℕ → ℕ → ℝ) (R : ℕ → ℕ → Vec3) (t : ℕ),
      (∀ j s, b j s = 0 ∨ b j s = 1) →
      (∀ j s, dot3 (R j s) (R j s) = 1) →
      |cRotCorr NW Nf b R t| ≤ cTransCorr NW Nf b t ∧
      cRotCorr NW Nf b R 0 = cTransCorr NW Nf b 0) := by
  have hsurv_01 : ∀ (b : ℕ → ℕ → ℝ) (j t' t : ℕ),
      (∀ s, b j s = 0 ∨ b j s = 1) → survProd b j t' t = 0 ∨ survProd b j t' t = 1 := by
    intro b j t' t hb
    unfold survProd
    induction t with
    | zero =>
      simp only [Nat.zero_add, Finset.prod_range_one, Nat.add_zero]
      exact hb t'
    | succ k ih =>
      rw [Finset.prod_range_succ]
      rcases ih with h0 | h1 <;> rcases hb (t' + (k + 1)) with hb0 | hb1 <;> simp [*]
  have hsurv_nonneg : ∀ (b : ℕ → ℕ → ℝ) (j t' t : ℕ),
      (∀ s, b j s = 0 ∨ b j s = 1) → 0 ≤ survProd b j t' t := by
    intro b j t' t hb
    rcases hsurv_01 b j t' t hb with h0 | h1 <;> linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dHbind dnH dHion1 dHion2 hne
    unfold observedEnthalpy
    have hdiff : dHion1 - dHion2 ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_, by ring⟩
    field_simp [hdiff]
    ring
  · intro dHbind dHion1 dHion2
    unfold observedEnthalpy; simp
  · intro KdS B KdW h1 h2 h3
    unfold dispApparentKd
    have : 0 < B / KdW := div_pos h2 h3
    nlinarith
  · unfold wisemanC fracBound table1Data
    norm_num
  · intro kappa RT dGon dGoff hkap hRT
    unfold eyringRate fesDeltaG
    have hk0 : kappa ≠ 0 := ne_of_gt hkap
    rw [mul_div_mul_left _ _ hk0, ← Real.exp_sub]
    congr 1
    ring
  · unfold fesDeltaG fesBenzamidine fesAmidinopiperidine
    norm_num
  · intro b j t' t hb
    unfold survProd
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    rcases hb t' with h0 | h1 <;> simp [*]
  · intro NW Nf b t hb
    refine ⟨?_, ?_⟩
    · unfold cTransCorr
      exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun t' _ => hsurv_nonneg b j t' (t + 1) (hb j)
    · unfold cTransCorr
      refine Finset.sum_le_sum fun j _ => ?_
      have hsub : Finset.range (Nf - (t + 1)) ⊆ Finset.range (Nf - t) :=
        Finset.range_mono (Nat.sub_le_sub_left (Nat.le_succ t) Nf)
      calc ∑ t' ∈ Finset.range (Nf - (t + 1)), survProd b j t' (t + 1)
          ≤ ∑ t' ∈ Finset.range (Nf - (t + 1)), survProd b j t' t := by
            refine Finset.sum_le_sum fun t' _ => ?_
            unfold survProd
            rw [Finset.prod_range_succ]
            have hnn : 0 ≤ ∏ m ∈ Finset.range (t + 1), b j (t' + m) := hsurv_nonneg b j t' t (hb j)
            rcases hb j (t' + (t + 1)) with h0 | h1
            · rw [h0, mul_zero]; exact hnn
            · rw [h1, mul_one]
        _ ≤ ∑ t' ∈ Finset.range (Nf - t), survProd b j t' t :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun t' _ _ => hsurv_nonneg b j t' t (hb j)
  · intro NW Nf b R t hb hR
    have hcs : ∀ u v : Vec3, dot3 u u = 1 → dot3 v v = 1 → |dot3 u v| ≤ 1 := by
      intro u v hu hv
      have hlag : (dot3 u v) ^ 2 + dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v := by
        unfold dot3 cross3; ring
      have hcross_nn : 0 ≤ dot3 (cross3 u v) (cross3 u v) := by
        unfold dot3; nlinarith
      have hsq : (dot3 u v) ^ 2 ≤ 1 := by rw [hu, hv, mul_one] at hlag; linarith
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    refine ⟨?_, ?_⟩
    · unfold cRotCorr cTransCorr
      calc |∑ j ∈ Finset.range NW, ∑ t' ∈ Finset.range (Nf - t),
              dot3 (R j t') (R j (t' + t)) * survProd b j t' t|
          ≤ ∑ j ∈ Finset.range NW, |∑ t' ∈ Finset.range (Nf - t),
              dot3 (R j t') (R j (t' + t)) * survProd b j t' t| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range NW, ∑ t' ∈ Finset.range (Nf - t),
              |dot3 (R j t') (R j (t' + t)) * survProd b j t' t| :=
            Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range NW, ∑ t' ∈ Finset.range (Nf - t), survProd b j t' t := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t' _ => ?_
            rw [abs_mul, abs_of_nonneg (hsurv_nonneg b j t' t (hb j))]
            have hab : |dot3 (R j t') (R j (t' + t))| ≤ 1 := hcs _ _ (hR j t') (hR j (t' + t))
            nlinarith [hsurv_nonneg b j t' t (hb j)]
    · unfold cRotCorr cTransCorr
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t' _ => ?_
      simp only [Nat.add_zero, hR j t', one_mul]

/-! ### Suite 3: Crystallography, Two-Temperature Boltzmann, H/D Contrast & Pyramidalization -/

theorem solution_crystallography_boltzmann_and_pyramidalization :
    -- (1) Two-state Boltzmann occupancy inversion and symmetry (Par10)
    (∀ R T dG : ℝ, 0 < R → 0 < T →
      0 < boltzOcc R T dG ∧ boltzOcc R T dG < 1 ∧
      boltzOcc R T 0 = 1 / 2 ∧
      boltzDeltaG R T (boltzOcc R T dG / (1 - boltzOcc R T dG)) = dG) ∧
    -- (2) Exact two-temperature van t Hoff recovery (dH, dS) fitting both T1 and T2 (Par10)
    (∀ R T1 T2 r1 r2 : ℝ, 0 < R → 0 < T1 → 0 < T2 → T1 ≠ T2 → 0 < r1 → 0 < r2 →
      let dH := vantHoffDH R T1 T2 r1 r2
      let dS := vantHoffDS R T1 T2 r1 r2
      dH - T1 * dS = boltzDeltaG R T1 r1 ∧ dH - T2 * dS = boltzDeltaG R T2 r2) ∧
    -- (3) Exchangeable H/D neutron scattering contrast & null-scattering crossover (Par34)
    (∀ bH bD : ℝ, bH < 0 → 0 < bD →
      (∀ q1 q2 : ℝ, q1 < q2 → effScatteringLength bH bD q1 < effScatteringLength bH bD q2) ∧
      let qNull := -bH / (bD - bH)
      0 < qNull ∧ qNull < 1 ∧ effScatteringLength bH bD qNull = 0) ∧
    -- (4) Resolution hierarchy, D2O pKw shift, SHELXL HFIX gains, pyramidalization & torsion barriers
    ((86 / 100 : ℝ) < 93 / 100 ∧ (93 / 100 : ℝ) < 145 / 100 ∧ (145 / 100 : ℝ) ≤ 150 / 100 ∧
      ((149 / 10 : ℝ) - 140 / 10) / 2 = 45 / 100 ∧
      (79 / 10 : ℝ) - 45 / 100 = 745 / 100 ∧
      shelxlCycle2.r1_4sig < shelxlCycle1.r1_4sig ∧
      shelxlCycle2.r1_all < shelxlCycle1.r1_all ∧
      shelxlCycle2.rfree_4sig < shelxlCycle1.rfree_4sig ∧
      shelxlCycle2.rfree_all < shelxlCycle1.rfree_all ∧
      shelxlCycle2.rfree_4sig - shelxlCycle2.r1_4sig <
        shelxlCycle1.rfree_4sig - shelxlCycle1.r1_4sig ∧
      shelxlCycle2.rfree_all - shelxlCycle2.r1_all <
        shelxlCycle1.rfree_all - shelxlCycle1.r1_all ∧
      (63 / 100 : ℝ) + 37 / 100 = 1 ∧
      (28 / 10 : ℝ) * (74 / 10) < (207 / 10 : ℝ) - (-6 / 10) ∧
      (48 / 10 : ℝ) * (6 / 100) < 29 / 100 ∧
      (100 / 100 : ℝ) - 64 / 100 = 36 / 100 ∧
      (54 / 100 : ℝ) - 50 / 100 = 4 / 100 ∧
      (40 : ℝ) + 140 = 180 ∧ (20 : ℝ) + 160 = 180 ∧
      (25 / 10 : ℝ) < 95 / 10 ∧ (160 / 10 : ℝ) < 380 / 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R T dG hR hT
    have hexp : 0 < Real.exp (-dG / (R * T)) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp (-dG / (R * T)) := by linarith
    refine ⟨by unfold boltzOcc; positivity, ?_, ?_, ?_⟩
    · unfold boltzOcc
      exact (div_lt_one hden).mpr (by linarith)
    · unfold boltzOcc
      simp [Real.exp_zero]
      norm_num
    · unfold boltzOcc boltzDeltaG
      have hratio : (1 / (1 + Real.exp (-dG / (R * T)))) /
          (1 - 1 / (1 + Real.exp (-dG / (R * T)))) = Real.exp (dG / (R * T)) := by
        have hne : 1 + Real.exp (-dG / (R * T)) ≠ 0 := ne_of_gt hden
        have hne2 : Real.exp (-dG / (R * T)) ≠ 0 := ne_of_gt hexp
        have hinv : (Real.exp (-dG / (R * T)))⁻¹ = Real.exp (dG / (R * T)) := by
          rw [← Real.exp_neg]; congr 1; ring
        calc (1 / (1 + Real.exp (-dG / (R * T)))) / (1 - 1 / (1 + Real.exp (-dG / (R * T))))
            = (Real.exp (-dG / (R * T)))⁻¹ := by field_simp [hne, hne2]; ring
          _ = Real.exp (dG / (R * T)) := hinv
      rw [hratio, Real.log_exp]
      have hRT : R * T ≠ 0 := ne_of_gt (mul_pos hR hT)
      field_simp [hRT]
  · intro R T1 T2 r1 r2 _hR hT1 hT2 hne hr1 hr2
    dsimp only
    unfold vantHoffDS vantHoffDH boltzDeltaG
    have hT1_0 : T1 ≠ 0 := ne_of_gt hT1
    have hT2_0 : T2 ≠ 0 := ne_of_gt hT2
    have hinv_ne : 1 / T1 - 1 / T2 ≠ 0 := by
      intro h0
      have : 1 / T1 = 1 / T2 := sub_eq_zero.mp h0
      have hEq : T2 = T1 := by
        have := congrArg (fun z => z * (T1 * T2)) this
        field_simp [hT1_0, hT2_0] at this
        linarith
      exact hne hEq.symm
    refine ⟨?_, ?_⟩
    · field_simp [hT1_0]; ring
    · rw [Real.log_div (ne_of_gt hr1) (ne_of_gt hr2)]
      field_simp [hT1_0, hT2_0, hinv_ne]
      ring
  · intro bH bD hbH hbD
    have hdiff : 0 < bD - bH := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro q1 q2 hlt
      unfold effScatteringLength
      nlinarith
    · exact div_pos (by linarith) hdiff
    · exact (div_lt_one hdiff).mpr (by linarith)
    · unfold effScatteringLength
      have hne : bD - bH ≠ 0 := ne_of_gt hdiff
      field_simp [hne]
      ring
  · unfold shelxlCycle1 shelxlCycle2
    norm_num

/-! ### Suite 4: Complete `Table 1` & Residence-Time Quantitative Audit (`Table 1`, `Par8`, `Par12`, `Par19`) -/

theorem solution_table1_and_residence_time_quantitative_audit :
    -- (1) Universal selectivity inversion across all 3 assays in Table 1
    (∀ a : AssayKind,
      (table1Data a .benzamidine .trypsin).mean < (table1Data a .amidinopiperidine .trypsin).mean ∧
      (table1Data a .amidinopiperidine .thrombin).mean < (table1Data a .benzamidine .thrombin).mean ∧
      (table1Data a .amidinopiperidine .thrombin).mean < (table1Data a .amidinopiperidine .trypsin).mean) ∧
    -- (2) Exact rational Trypsin, Thrombin, and double-selectivity ratios in Table 1
    ((table1Data .kiFluorescence .amidinopiperidine .trypsin).mean /
        (table1Data .kiFluorescence .benzamidine .trypsin).mean = 820 / 69 ∧
      (table1Data .kdDirectITC .amidinopiperidine .trypsin).mean /
        (table1Data .kdDirectITC .benzamidine .trypsin).mean = 1430 / 207 ∧
      (table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean /
        (table1Data .kdDisplacementITC .benzamidine .trypsin).mean = 1830 / 119 ∧
      ((table1Data .kiFluorescence .amidinopiperidine .trypsin).mean /
        (table1Data .kiFluorescence .benzamidine .trypsin).mean) *
       ((table1Data .kiFluorescence .benzamidine .thrombin).mean /
        (table1Data .kiFluorescence .amidinopiperidine .thrombin).mean) = 15826 / 414 ∧
      ((table1Data .kdDirectITC .amidinopiperidine .trypsin).mean /
        (table1Data .kdDirectITC .benzamidine .trypsin).mean) *
       ((table1Data .kdDirectITC .benzamidine .thrombin).mean /
        (table1Data .kdDirectITC .amidinopiperidine .thrombin).mean) = 507650 / 22149 ∧
      ((table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean /
        (table1Data .kdDisplacementITC .benzamidine .trypsin).mean) *
       ((table1Data .kdDisplacementITC .benzamidine .thrombin).mean /
        (table1Data .kdDisplacementITC .amidinopiperidine .thrombin).mean) = 832650 / 23443) ∧
    -- (3) Quantitative Table 1 Trypsin Delta Delta G^0(AP - Bz) at 298.15 K matching Par19 (4.7-6.8 kJ/mol)
    (let RT := gasConstKJ * tempITC
     47 / 10 < RT * Real.log ((table1Data .kdDirectITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDirectITC .benzamidine .trypsin).mean) ∧
     RT * Real.log ((table1Data .kdDirectITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDirectITC .benzamidine .trypsin).mean) < 49 / 10 ∧
     67 / 10 < RT * Real.log ((table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDisplacementITC .benzamidine .trypsin).mean) ∧
     RT * Real.log ((table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDisplacementITC .benzamidine .trypsin).mean) < 69 / 10 ∧
     60 / 10 < RT * Real.log ((table1Data .kiFluorescence .amidinopiperidine .trypsin).mean /
       (table1Data .kiFluorescence .benzamidine .trypsin).mean) ∧
     RT * Real.log ((table1Data .kiFluorescence .amidinopiperidine .trypsin).mean /
       (table1Data .kiFluorescence .benzamidine .trypsin).mean) < 62 / 10) ∧
    -- (4) Exact Par12 residence-time factorization (W2/W3 vs W1: pocket confinement x intrinsic bare-residue factor)
    (let bareTyr := tauW1_Par12 / normTauW1_Par12
     let bareAsp := tauW2W3_Par12 / normTauW2W3_Par12
     tauW2W3_Par12 / tauW1_Par12 = (normTauW2W3_Par12 / normTauW1_Par12) * (bareAsp / bareTyr) ∧
     184 / 100 < bareTyr ∧ bareTyr < 186 / 100 ∧
     625 / 100 < bareAsp ∧ bareAsp < 626 / 100 ∧
     244 / 100 < normTauW2W3_Par12 / normTauW1_Par12 ∧
     338 / 100 < bareAsp / bareTyr ∧
     826 / 100 < tauW2W3_Par12 / tauW1_Par12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    cases a <;> (unfold table1Data; norm_num)
  · unfold table1Data; norm_num
  · dsimp only
    unfold gasConstKJ tempITC table1Data
    have hr1 : (143 : ℝ) / (207 / 10) = 1430 / 207 := by norm_num
    have hr2 : (366 : ℝ) / (238 / 10) = 1830 / 119 := by norm_num
    have hr3 : (164 : ℝ) / (138 / 10) = 820 / 69 := by norm_num
    rw [hr1, hr2, hr3]
    have hl1_lo : (192 / 100 : ℝ) < Real.log (1430 / 207) :=
      log_gt_of_cubic_neg (by norm_num) (by norm_num) (n := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl1_hi : Real.log (1430 / 207) < 195 / 100 :=
      log_lt_of_cubic_pos (by norm_num) (by norm_num) (n := 4) (by norm_num) (by norm_num)
    have hl2_lo : (272 / 100 : ℝ) < Real.log (1830 / 119) :=
      log_gt_of_cubic_neg (by norm_num) (by norm_num) (n := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl2_hi : Real.log (1830 / 119) < 275 / 100 :=
      log_lt_of_cubic_pos (by norm_num) (by norm_num) (n := 5) (by norm_num) (by norm_num)
    have hl3_lo : (246 / 100 : ℝ) < Real.log (820 / 69) :=
      log_gt_of_cubic_neg (by norm_num) (by norm_num) (n := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hl3_hi : Real.log (820 / 69) < 249 / 100 :=
      log_lt_of_cubic_pos (by norm_num) (by norm_num) (n := 5) (by norm_num) (by norm_num)
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · dsimp only
    unfold tauW1_Par12 tauW2W3_Par12 normTauW1_Par12 normTauW2W3_Par12
    norm_num

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC6120877.xml`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Equ2, Par55, Par58): Eq. (2) omits mandatory 1/C(0) normalization factor
    ((∀ C0 tau : ℝ, 0 < C0 → 0 < tau →
      (∀ t : ℝ, HasDerivAt (expSurvIntegral C0 tau) (expSurv C0 tau t) t) ∧
      Filter.Tendsto (expSurvIntegral C0 tau) Filter.atTop (nhds (C0 * tau)) ∧
      (C0 ≠ 1 → C0 * tau ≠ tau) ∧
      (C0 * tau) / expSurv C0 tau 0 = tau) ∧
     (∀ (NW L : ℕ) (dt : ℝ), 0 < NW → 2 ≤ L → 0 < dt →
      let C := fun k : ℕ => (NW : ℝ) * ((L : ℝ) - (k : ℝ))
      trapzUniform dt L C = dt * (NW : ℝ) * (L : ℝ) ^ 2 / 2 ∧
      trapzUniform dt L C / C 0 = dt * (L : ℝ) / 2 ∧
      trapzUniform dt L C ≠ trapzUniform dt L C / C 0)) ∧
    -- Erratum 2 (Equ1, Equ3, Par54, Par57): off-by-one 0-indexed bounds & contradictory two-time B_j(t')
    ((∀ NW Nf : ℕ,
      cTransPrinted NW Nf (fun _ _ => 1) 0 = ((NW : ℝ) + 1) * ((Nf : ℝ) + 1) ∧
      cTransCorr NW Nf (fun _ _ => 1) 0 = (NW : ℝ) * (Nf : ℝ) ∧
      cTransPrinted NW Nf (fun _ _ => 1) 0 ≠ cTransCorr NW Nf (fun _ _ => 1) 0) ∧
     (let bRun : ℕ → ℕ → ℝ := fun _ k => if k < 3 then 1 else 0
      cTransCorr 1 5 bRun 2 = 1 ∧
      cTransCorr 1 5 (twoTimeIndicator bRun 2) 2 = 0 ∧
      cTransCorr 1 5 bRun 2 ≠ cTransCorr 1 5 (twoTimeIndicator bRun 2) 2)) ∧
    -- Erratum 3 (Par53): R_y = R_x x R_z defines a left-handed frame (det = -1), while Eq. 3 dot product is sign-invariant
    ((∀ rx rz : Vec3, isOrthonormalPair rx rz →
      det3 rx (cross3 rx rz) rz = -1 ∧
      det3 rx (cross3 rz rx) rz = 1 ∧
      cross3 rx (cross3 rx rz) = (-rz.1, -rz.2.1, -rz.2.2)) ∧
     (∀ rx1 rz1 rx2 rz2 : Vec3,
      dot3 (cross3 rx1 rz1) (cross3 rx2 rz2) = dot3 (cross3 rz1 rx1) (cross3 rz2 rx2))) ∧
    -- Erratum 4 (Par10 vs Fig. 1b & Par12 vs Par18): two-T W2 Boltzmann inconsistency & W1 10.6 vs 6 ps contradiction
    ((let dG100 := boltzDeltaG gasConstKJ tempCryo 3
      let dG295 := boltzDeltaG gasConstKJ tempRT (53 / 47)
      let dH_vh := vantHoffDH gasConstKJ tempCryo tempRT 3 (53 / 47)
      let dS_vh := vantHoffDS gasConstKJ tempCryo tempRT 3 (53 / 47)
      91 / 100 < dG100 ∧ dG295 < 30 / 100 ∧ 3 * dG295 < dG100 ∧
      dG295 < 8 / 10 ∧ 8 / 10 < dG100 ∧
      122 / 100 < dH_vh ∧ 3 / 1000 < dS_vh) ∧
     (tauW1_Par18 ≠ tauW1_Par12 ∧
      tauW1_Par18 < tauW1_Par12 * Real.log 2 ∧
      73 / 10 < tauW1_Par12 * Real.log 2 ∧
      |normTauW1_Par12 - tauW1_Par18| < 3 / 10)) ∧
    -- Erratum 5 (Table 1 vs Par8 error-bar gaps & verbatim XML residue/nomenclature errata Par33/39/41/50)
    (((table1Data .kdDirectITC .amidinopiperidine .trypsin).mean +
        (table1Data .kdDirectITC .amidinopiperidine .trypsin).sd <
      (table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean -
        (table1Data .kdDisplacementITC .amidinopiperidine .trypsin).sd) ∧
     ((table1Data .kiFluorescence .benzamidine .thrombin).mean +
        (table1Data .kiFluorescence .benzamidine .thrombin).sd <
      (table1Data .kdDirectITC .benzamidine .thrombin).mean -
        (table1Data .kdDirectITC .benzamidine .thrombin).sd) ∧
     (table1Data .kdDirectITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDirectITC .benzamidine .trypsin).mean < 7 ∧
     15 < (table1Data .kdDisplacementITC .amidinopiperidine .trypsin).mean /
       (table1Data .kdDisplacementITC .benzamidine .trypsin).mean ∧
     printedTyrResPar50 ≠ actualTyrResTrypsin ∧
     printedAMCMethylPosPar41 ≠ actualAMCMethylPos) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- Erratum 1a: exponential survival integral
    intro C0 tau hC0 htau
    have htau0 : tau ≠ 0 := ne_of_gt htau
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t
      unfold expSurvIntegral expSurv
      have hlin : HasDerivAt (fun s => -s / tau) (-1 / tau) t := by
        simpa using (hasDerivAt_id t).neg.div_const tau
      have hexp : HasDerivAt (fun s => Real.exp (-s / tau)) (Real.exp (-t / tau) * (-1 / tau)) t :=
        hlin.exp
      have hsub : HasDerivAt (fun s => 1 - Real.exp (-s / tau))
          (0 - Real.exp (-t / tau) * (-1 / tau)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub hexp
      have hmul := hsub.const_mul (C0 * tau)
      have heq : C0 * tau * (0 - Real.exp (-t / tau) * (-1 / tau)) = C0 * Real.exp (-t / tau) := by
        field_simp [htau0]
        ring
      rwa [heq] at hmul
    · unfold expSurvIntegral
      have hdiv : Filter.Tendsto (fun T : ℝ => -T / tau) Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun T : ℝ => T / tau) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_div_const htau Filter.tendsto_id
        have h2 : Filter.Tendsto (fun T : ℝ => -(T / tau)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp h1
        exact h2.congr (fun T => by rw [neg_div])
      have hexp0 : Filter.Tendsto (fun T : ℝ => Real.exp (-T / tau)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hdiv
      have h1sub : Filter.Tendsto (fun T : ℝ => 1 - Real.exp (-T / tau)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hexp0
      have hmul := h1sub.const_mul (C0 * tau)
      simpa using hmul
    · intro hne heq
      have : (C0 - 1) * tau = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hne (sub_eq_zero.mp h1)
      · exact htau0 h2
    · unfold expSurv
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      have hC0_0 : C0 ≠ 0 := ne_of_gt hC0
      field_simp [hC0_0]
  · -- Erratum 1b: discrete trapezoidal sum (Par56)
    intro NW L dt hNW hL hdt
    dsimp only
    have hsum_ico : ∑ k ∈ Finset.Ico 1 L, ((L : ℝ) - (k : ℝ)) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
      have hrange : ∑ k ∈ Finset.range L, ((L : ℝ) - (k : ℝ)) = (L : ℝ) * ((L : ℝ) + 1) / 2 := by
        have hsum_id : ∑ k ∈ Finset.range L, (k : ℝ) = (L : ℝ) * ((L : ℝ) - 1) / 2 := by
          clear hNW hL hdt
          induction L with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum_id]
        ring
      have hsplit : ∑ k ∈ Finset.range L, ((L : ℝ) - (k : ℝ)) =
          (L : ℝ) + ∑ k ∈ Finset.Ico 1 L, ((L : ℝ) - (k : ℝ)) := by
        have hLpos : 0 < L := by omega
        have hmem : (0 : ℕ) ∈ Finset.range L := Finset.mem_range.mpr hLpos
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : (Finset.range L).erase 0 = Finset.Ico 1 L := by
          ext k
          simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
          omega
        rw [herase]
        simp
      linarith
    have htrap : trapzUniform dt L (fun k => (NW : ℝ) * ((L : ℝ) - (k : ℝ))) =
        dt * (NW : ℝ) * (L : ℝ) ^ 2 / 2 := by
      unfold trapzUniform
      rw [← Finset.mul_sum, hsum_ico]
      simp only [Nat.cast_zero, sub_zero, sub_self, mul_zero, zero_div, add_zero]
      ring
    have hNW_pos : (0 : ℝ) < (NW : ℝ) := Nat.cast_pos.mpr hNW
    have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hC0_pos : (0 : ℝ) < (NW : ℝ) * ((L : ℝ) - (0 : ℕ)) := by simp; nlinarith
    refine ⟨htrap, ?_, ?_⟩
    · rw [htrap]
      simp only [Nat.cast_zero, sub_zero]
      have hne : (NW : ℝ) * (L : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    · rw [htrap]
      simp only [Nat.cast_zero, sub_zero]
      have hne : (NW : ℝ) * (L : ℝ) ≠ 0 := by positivity
      have hdiv : dt * (NW : ℝ) * (L : ℝ) ^ 2 / 2 / ((NW : ℝ) * (L : ℝ)) = dt * (L : ℝ) / 2 := by
        field_simp [hne]
      rw [hdiv]
      have hNW_ge1 : (1 : ℝ) ≤ (NW : ℝ) := by exact_mod_cast hNW
      have hgt : 1 < (NW : ℝ) * (L : ℝ) := by nlinarith
      intro heq
      have : dt * (L : ℝ) / 2 * ((NW : ℝ) * (L : ℝ) - 1) = 0 := by linarith
      have hpos1 : 0 < dt * (L : ℝ) / 2 := by positivity
      have hpos2 : 0 < (NW : ℝ) * (L : ℝ) - 1 := by linarith
      nlinarith
  · -- Erratum 2a: off-by-one 0-indexed summation bounds
    intro NW Nf
    have h1 : cTransPrinted NW Nf (fun _ _ => 1) 0 = ((NW : ℝ) + 1) * ((Nf : ℝ) + 1) := by
      unfold cTransPrinted survProd
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h2 : cTransCorr NW Nf (fun _ _ => 1) 0 = (NW : ℝ) * (Nf : ℝ) := by
      unfold cTransCorr survProd
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2]
    have hNW_nn : (0 : ℝ) ≤ (NW : ℝ) := Nat.cast_nonneg NW
    have hNf_nn : (0 : ℝ) ≤ (Nf : ℝ) := Nat.cast_nonneg Nf
    linarith
  · -- Erratum 2b: contradictory Par54 two-time B_j(t') indicator witness
    dsimp only
    have htrue : cTransCorr 1 5 (fun _ k => if k < 3 then 1 else 0) 2 = 1 := by
      unfold cTransCorr survProd
      norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
    have htwo : cTransCorr 1 5 (twoTimeIndicator (fun _ k => if k < 3 then 1 else 0) 2) 2 = 0 := by
      unfold cTransCorr survProd twoTimeIndicator
      norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
    exact ⟨htrue, htwo, by rw [htrue, htwo]; norm_num⟩
  · -- Erratum 3a: left-handed Par53 frame
    intro rx rz ⟨hx, hz, hxz⟩
    have hdet1 : det3 rx (cross3 rx rz) rz = -(dot3 rx rx * dot3 rz rz - (dot3 rx rz) ^ 2) := by
      simp only [det3, cross3, dot3]; ring
    have hdet2 : det3 rx (cross3 rz rx) rz = dot3 rx rx * dot3 rz rz - (dot3 rx rz) ^ 2 := by
      simp only [det3, cross3, dot3]; ring
    refine ⟨by rw [hdet1, hx, hz, hxz]; norm_num, by rw [hdet2, hx, hz, hxz]; norm_num, ?_⟩
    have hbac1 : (cross3 rx (cross3 rx rz)).1 = dot3 rx rz * rx.1 - dot3 rx rx * rz.1 := by
      simp only [cross3, dot3]; ring
    have hbac2 : (cross3 rx (cross3 rx rz)).2.1 = dot3 rx rz * rx.2.1 - dot3 rx rx * rz.2.1 := by
      simp only [cross3, dot3]; ring
    have hbac3 : (cross3 rx (cross3 rx rz)).2.2 = dot3 rx rz * rx.2.2 - dot3 rx rx * rz.2.2 := by
      simp only [cross3, dot3]; ring
    apply Prod.ext
    · rw [hbac1, hxz, hx]; ring
    · apply Prod.ext
      · rw [hbac2, hxz, hx]; ring
      · rw [hbac3, hxz, hx]; ring
  · -- Erratum 3b: sign invariance of Eq. 3 rotational dot product
    intro rx1 rz1 rx2 rz2
    unfold dot3 cross3
    ring
  · -- Erratum 4a: two-temperature W2 Boltzmann inconsistency
    dsimp only
    unfold vantHoffDS vantHoffDH boltzDeltaG gasConstKJ tempCryo tempRT
    have hln3_lo : (1095 / 1000 : ℝ) < Real.log 3 :=
      log_gt_of_cubic_neg (by norm_num) (by norm_num) (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hln3_hi : Real.log 3 < 1100 / 1000 :=
      log_lt_of_cubic_pos (by norm_num) (by norm_num) (n := 4) (by norm_num) (by norm_num)
    have hln53_hi : Real.log (53 / 47) < 122 / 1000 :=
      log_lt_of_cubic_pos (by norm_num) (by norm_num) (n := 1) (by norm_num) (by norm_num)
    have hln_div : Real.log (3 / (53 / 47)) = Real.log 3 - Real.log (53 / 47) :=
      Real.log_div (by norm_num) (by norm_num)
    have hden : (1 / 100 - 1 / 295 : ℝ) = 195 / 29500 := by norm_num
    rw [hln_div, hden]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · -- Erratum 4b: W1 residence time 10.6 ps (Par12) vs 6 ps (Par18)
    unfold tauW1_Par18 tauW1_Par12 normTauW1_Par12
    have hln2_lo : (69 / 100 : ℝ) < Real.log 2 :=
      log_gt_of_cubic_neg (by norm_num) (by norm_num) (n := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨by norm_num, by nlinarith, by nlinarith, by norm_num⟩
  · -- Erratum 5: Table 1 disjoint error intervals, Par8 range & XML residue/nomenclature errata
    unfold table1Data printedTyrResPar50 actualTyrResTrypsin printedAMCMethylPosPar41 actualAMCMethylPos
    norm_num

end

end BioProblems.TrypsinWaterBindingThermodynamics
