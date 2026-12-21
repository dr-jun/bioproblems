import BioProblems.Statements.StemCellCycleCriticality

/-!
# Verified Proofs: Cell Cycle Criticality for Stem Cell Population Control & Hopf Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.StemCellCycleCriticality` for Simons & Karin (2025/2026),
*Molecular Systems Biology* 22(2):4 (`PMC12864836`).
-/

namespace BioProblems.Proofs.StemCellCycleCriticality

open BioProblems.Statements.StemCellCycleCriticality

private lemma saddleNodeTime_hasDeriv (μ : ℝ) (hμ : 0 < μ) :
    HasDerivAt saddleNodeTime (-(saddleNodeSens μ)) μ := by
  unfold saddleNodeTime saddleNodeSens
  have hμne : μ ≠ 0 := ne_of_gt hμ
  have hrp : HasDerivAt (fun x : ℝ => Real.rpow x (-(1 : ℝ) / 2))
      ((-(1 : ℝ) / 2) * Real.rpow μ (-(1 : ℝ) / 2 - 1)) μ :=
    Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2) (Or.inl hμne)
  have hfn : ∀ᶠ x in nhds μ, saddleNodeTime x = Real.pi * Real.rpow x (-(1 : ℝ) / 2) := by
    filter_upwards [Ioi_mem_nhds hμ] with x hx
    unfold saddleNodeTime
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg (le_of_lt hx)]
    have hneg : -((1 : ℝ) / 2) = -(1 : ℝ) / 2 := by ring
    rw [hneg]
    rfl
  have hmul := hrp.const_mul Real.pi
  have hEq : Real.pi * (-(1 : ℝ) / 2 * Real.rpow μ (-(1 : ℝ) / 2 - 1)) =
      -(Real.pi / 2 * Real.rpow μ (-(3 : ℝ) / 2)) := by
    have hexp : -(1 : ℝ) / 2 - 1 = -(3 : ℝ) / 2 := by norm_num
    rw [hexp]; ring
  rw [hEq] at hmul
  exact hmul.congr_of_eventuallyEq hfn

/-- Proof of Target 1: Fate balance, discrete-vs-continuous growth inequality, saddle-node
trajectory, and critical divergence of `T(μ)` and `-T'(μ)` as `μ → 0⁺`. -/
theorem solution_fate_balance_and_saddle_node_divergence :
    TargetFateBalanceAndSaddleNodeDivergence := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro PR h0 h1
    unfold fateBalance
    refine ⟨by ring, by linarith, by linarith, ?_, by ring⟩
    constructor <;> intro h <;> linarith
  · intro T θ hT hθ
    have hpos : 0 < 1 + θ := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold exactGrowthRate approxGrowthRate
      have hlog : Real.log (1 + θ) ≤ θ := by
        have h := Real.log_le_sub_one_of_pos hpos
        linarith
      exact div_le_div_of_nonneg_right hlog (le_of_lt hT)
    · unfold exactGrowthRate approxGrowthRate
      constructor
      · intro heq
        have hTne : T ≠ 0 := ne_of_gt hT
        have hlog_eq : Real.log (1 + θ) = θ := by
          have := congrArg (fun x => x * T) heq
          field_simp [hTne] at this
          linarith
        by_contra hne
        have h1ne : 1 + θ ≠ 1 := by intro h; apply hne; linarith
        have hstrict : Real.log (1 + θ) < (1 + θ) - 1 :=
          Real.log_lt_sub_one_of_pos hpos h1ne
        linarith
      · intro hz; rw [hz]; simp
    · unfold exactGrowthRate
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))
      simp only [zero_add] at h1
      have h2 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      have h3 := h2.div_const T
      have hEq : (1 / (1 + 0)) / T = 1 / T := by norm_num
      simpa only [hEq] using h3
  · intro μ t hμ hcos
    unfold saddleNodeTraj
    have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
    have hin : HasDerivAt (fun s : ℝ => Real.sqrt μ * s) (Real.sqrt μ * 1) t :=
      (hasDerivAt_id t).const_mul (Real.sqrt μ)
    simp only [mul_one] at hin
    have htan := (Real.hasDerivAt_tan hcos).comp t hin
    have hmul := htan.const_mul (Real.sqrt μ)
    have hsec : 1 / Real.cos (Real.sqrt μ * t) ^ 2 = 1 + Real.tan (Real.sqrt μ * t) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hcs : Real.cos (Real.sqrt μ * t) ^ 2 + Real.sin (Real.sqrt μ * t) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq _
      field_simp [hcos]
      linarith
    have hEq : Real.sqrt μ * (1 / Real.cos (Real.sqrt μ * t) ^ 2 * Real.sqrt μ) =
        (Real.sqrt μ * Real.tan (Real.sqrt μ * t)) ^ 2 + μ := by
      rw [hsec]
      calc
        Real.sqrt μ * ((1 + Real.tan (Real.sqrt μ * t) ^ 2) * Real.sqrt μ)
          = Real.sqrt μ ^ 2 * Real.tan (Real.sqrt μ * t) ^ 2 + Real.sqrt μ ^ 2 := by ring
        _ = (Real.sqrt μ * Real.tan (Real.sqrt μ * t)) ^ 2 + μ := by
          have h1 : (Real.sqrt μ * Real.tan (Real.sqrt μ * t)) ^ 2 =
              Real.sqrt μ ^ 2 * Real.tan (Real.sqrt μ * t) ^ 2 := by ring
          rw [h1, hsq]
    exact (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv hEq
  · intro μ hμ
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    refine ⟨by unfold saddleNodeTime; positivity, saddleNodeTime_hasDeriv μ hμ, ?_⟩
    unfold saddleNodeSens
    have hrp : 0 < Real.rpow μ (-(3 : ℝ) / 2) := Real.rpow_pos_of_pos hμ _
    positivity
  · -- Critical divergence of `saddleNodeTime` and `saddleNodeSens` as `μ → 0⁺`
    constructor
    · rw [Filter.tendsto_atTop]
      intro M
      have hpi : 0 < Real.pi := Real.pi_pos
      set K : ℝ := max 1 M
      have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 1 M)
      set δ : ℝ := (Real.pi / K) ^ 2
      have hδ_pos : 0 < δ := by positivity
      have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        have h1 : Set.Iio δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)
        have h2 : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
        have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio δ = Set.Ioo 0 δ := by
          ext x; simp [Set.mem_Ioo]
        rw [← hinter]
        exact Filter.inter_mem h2 h1
      filter_upwards [hmem] with μ hμ
      rcases hμ with ⟨hμ0, hμδ⟩
      have hsq_lt : Real.sqrt μ < Real.pi / K := by
        have h1 : Real.sqrt μ < Real.sqrt δ := Real.sqrt_lt_sqrt (le_of_lt hμ0) hμδ
        rwa [Real.sqrt_sq (by positivity : 0 ≤ Real.pi / K)] at h1
      have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
      have hK_le : K ≤ Real.pi / Real.sqrt μ := by
        rw [le_div_iff₀ hsq_pos]
        have := (lt_div_iff₀ hK_pos).mp hsq_lt
        linarith
      have hM_le : M ≤ K := le_max_right 1 M
      unfold saddleNodeTime
      linarith
    · rw [Filter.tendsto_atTop]
      intro M
      have hpi : 0 < Real.pi := Real.pi_pos
      set K : ℝ := max 1 M
      have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left 1 M)
      set c : ℝ := min 1 (Real.pi / (2 * K))
      have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
      have hc_le1 : c ≤ 1 := min_le_left _ _
      have hc_le : c ≤ Real.pi / (2 * K) := min_le_right _ _
      set δ : ℝ := c ^ 2
      have hδ_pos : 0 < δ := by positivity
      have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        have h1 : Set.Iio δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          nhdsWithin_le_nhds (Iio_mem_nhds hδ_pos)
        have h2 : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := self_mem_nhdsWithin
        have hinter : Set.Ioi (0 : ℝ) ∩ Set.Iio δ = Set.Ioo 0 δ := by
          ext x; simp [Set.mem_Ioo]
        rw [← hinter]
        exact Filter.inter_mem h2 h1
      filter_upwards [hmem] with μ hμ
      rcases hμ with ⟨hμ0, hμδ⟩
      have hsq_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ0
      have hsq_lt : Real.sqrt μ < c := by
        have h1 : Real.sqrt μ < Real.sqrt δ := Real.sqrt_lt_sqrt (le_of_lt hμ0) hμδ
        rwa [Real.sqrt_sq (le_of_lt hc_pos)] at h1
      have hsq_lt1 : Real.sqrt μ < 1 := lt_of_lt_of_le hsq_lt hc_le1
      have hrp_eq : Real.rpow μ (-(3 : ℝ) / 2) = 1 / (Real.sqrt μ ^ 3) := by
        change μ ^ (-(3 : ℝ) / 2) = 1 / (Real.sqrt μ ^ 3)
        have h3 : (-(3 : ℝ) / 2) = -(((1 : ℝ) / 2) * (3 : ℕ)) := by norm_num
        rw [h3, Real.rpow_neg (le_of_lt hμ0), Real.rpow_mul (le_of_lt hμ0), Real.rpow_natCast,
          ← Real.sqrt_eq_rpow, one_div]
      have hcube_le : Real.sqrt μ ^ 3 ≤ Real.sqrt μ := by
        nlinarith [sq_nonneg (Real.sqrt μ)]
      have hinv : 1 / Real.sqrt μ ≤ 1 / (Real.sqrt μ ^ 3) :=
        one_div_le_one_div_of_le (by positivity) hcube_le
      have hK_le : K ≤ (Real.pi / 2) * (1 / Real.sqrt μ) := by
        have hmul : Real.sqrt μ * K ≤ Real.pi / 2 := by
          have h1 : Real.sqrt μ < Real.pi / (2 * K) := lt_of_lt_of_le hsq_lt hc_le
          have h2 := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp h1
          linarith
        have hdiv : K ≤ (Real.pi / 2) / Real.sqrt μ := (le_div_iff₀ hsq_pos).mpr (by linarith)
        simpa [div_eq_mul_inv] using hdiv
      have hM_le : M ≤ K := le_max_right 1 M
      unfold saddleNodeSens
      rw [hrp_eq]
      nlinarith

/-- Proof of Target 2: Niche-ligand ODE solution, mitogen vs. chalone feedback slopes, and
single-compartment stability sign criterion. -/
theorem solution_single_compartment_ligand_feedback_and_topology_sign_law :
    TargetSingleCompartmentLigandFeedbackAndTopologySignLaw := by
  refine ⟨?_, ?_, ?_⟩
  · intro p kDeg N l0 t hp hk hN
    have hkN : 0 < kDeg * N := mul_pos hk hN
    have hkN_ne : kDeg * N ≠ 0 := ne_of_gt hkN
    refine ⟨?_, ?_, ?_⟩
    · unfold ligandAnalytic ligandQSS
      have hin : HasDerivAt (fun s : ℝ => -(kDeg * N) * s) (-(kDeg * N) * 1) t :=
        (hasDerivAt_id t).const_mul (-(kDeg * N))
      simp only [mul_one] at hin
      have hexp := hin.exp
      have hmul := hexp.const_mul (l0 - p / (kDeg * N))
      have hadd := hmul.const_add (p / (kDeg * N))
      have hEq : (l0 - p / (kDeg * N)) * (Real.exp (-(kDeg * N) * t) * -(kDeg * N)) =
          p - kDeg * N * (p / (kDeg * N) + (l0 - p / (kDeg * N)) * Real.exp (-(kDeg * N) * t)) := by
        field_simp [hkN_ne]
        ring
      simpa only [hEq] using hadd
    · unfold ligandAnalytic; simp
    · unfold ligandAnalytic
      have h1 : Filter.Tendsto (fun s : ℝ => -(kDeg * N) * s) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
      have h2 : Filter.Tendsto (fun s : ℝ => Real.exp (-(kDeg * N) * s)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp h1
      have h3 := (h2.const_mul (l0 - ligandQSS p kDeg N)).const_add (ligandQSS p kDeg N)
      simpa using h3
  · intro α β p kDeg N hα hβ hp hk hN
    have hk_ne : kDeg ≠ 0 := ne_of_gt hk
    have hN_ne : N ≠ 0 := ne_of_gt hN
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold mitogenFeedback
      have hd : HasDerivAt (fun x : ℝ => kDeg * x) (kDeg * 1) N :=
        (hasDerivAt_id N).const_mul kDeg
      simp only [mul_one] at hd
      have hinv := hd.inv (mul_ne_zero hk_ne hN_ne)
      have hmul := hinv.const_mul (α * p)
      have hEq : α * p * (-kDeg / (kDeg * N) ^ 2) = -(α * p / (kDeg * N ^ 2)) := by
        field_simp [hk_ne, hN_ne]
      rw [hEq] at hmul
      exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by
        simp [div_eq_mul_inv])
    · have : 0 < α * p / (kDeg * N ^ 2) := by positivity
      linarith
    · unfold chaloneFeedback
      have h := ((hasDerivAt_id N).const_mul (β * kDeg)).div_const p
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
    · positivity
  · intro f Φ θ Ns f' Φ' θ' hNs hTs hθz hf hΦ hθ
    have hTs_ne : Φ (f Ns) ≠ 0 := ne_of_gt hTs
    have hTcomp : HasDerivAt (fun N => Φ (f N)) (Φ' * f') Ns := hΦ.comp Ns hf
    have hθcomp : HasDerivAt (fun N => θ (Φ (f N))) (θ' * (Φ' * f')) Ns := hθ.comp Ns hTcomp
    have hquot : HasDerivAt (fun N => N / Φ (f N))
        ((1 * Φ (f Ns) - Ns * (Φ' * f')) / (Φ (f Ns)) ^ 2) Ns :=
      (hasDerivAt_id Ns).div hTcomp hTs_ne
    have hprod := hquot.mul hθcomp
    refine ⟨?_, ?_⟩
    · exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by rw [hθz]; ring)
    intro hΦneg
    have hfac : 0 < Ns / Φ (f Ns) := div_pos hNs hTs
    constructor
    · intro hneg
      have hprod_neg : θ' * Φ' * f' < 0 := by nlinarith
      have : (θ' * f') * Φ' < 0 := by linarith
      nlinarith
    · intro hpos
      have : θ' * Φ' * f' < 0 := by nlinarith
      nlinarith

/-- Proof of Target 3: Exact two-compartment equilibrium, `2 × 2` Jacobian, Routh–Hurwitz
Hopf-instability audit for Eqs. (17)–(18), and RD vs. DR criticality dichotomy. -/
theorem solution_two_compartment_hopf_instability_audit :
    TargetTwoCompartmentHopfInstabilityAudit := by
  refine ⟨?_, ?_, ?_⟩
  · intro Tfn θfn γ Ns Ds hγ hNs hTs
    have hfac : 0 < Ns / Tfn Ds := div_pos hNs hTs
    have hfac_ne : Ns / Tfn Ds ≠ 0 := ne_of_gt hfac
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hTs_ne : Tfn Ds ≠ 0 := ne_of_gt hTs
    unfold stemDrift diffDrift
    constructor
    · rintro ⟨h1, h2⟩
      have hθz : θfn (Tfn Ds) = 0 := (mul_eq_zero.mp h1).resolve_left hfac_ne
      rw [hθz, sub_zero, mul_one] at h2
      have hDs : Ds = Ns / (γ * Tfn Ds) := by
        field_simp [hγne, hTs_ne]
        have hmul := congrArg (fun x => x * Tfn Ds) h2
        field_simp [hTs_ne] at hmul
        linarith
      exact ⟨hθz, hDs⟩
    · rintro ⟨hθz, hDs⟩
      refine ⟨by simp [hθz], ?_⟩
      rw [hθz, sub_zero, mul_one]
      have hγD : γ * Ds = Ns / Tfn Ds := by
        nth_rw 1 [hDs]
        field_simp [hγne, hTs_ne]
      linarith
  · intro Tfn θfn γ Ns Ds T' θ' hγ hNs hDs hTs hθz hDeq hT' hθ'
    have hTs_ne : Tfn Ds ≠ 0 := ne_of_gt hTs
    have hγne : γ ≠ 0 := ne_of_gt hγ
    have hbal : Ns / Tfn Ds = γ * Ds := by
      nth_rw 2 [hDeq]
      field_simp [hγne, hTs_ne]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ∂(stemDrift)/∂N = 0
      unfold stemDrift
      have h := ((hasDerivAt_id Ns).div_const (Tfn Ds)).mul_const (θfn (Tfn Ds))
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by simp [hθz])
    · -- ∂(stemDrift)/∂D = γ D_s θ' T'
      unfold stemDrift
      have hθcomp : HasDerivAt (fun D => θfn (Tfn D)) (θ' * T') Ds := hθ'.comp Ds hT'
      have hinv : HasDerivAt (fun D => Ns / Tfn D) (Ns * (-T' / Tfn Ds ^ 2)) Ds := by
        have hi := (hT'.inv hTs_ne).const_mul Ns
        exact hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun D => by
          simp [div_eq_mul_inv])
      have hprod := hinv.mul hθcomp
      exact (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by rw [hθz, hbal]; ring)
    · -- ∂(diffDrift)/∂N = 1 / T_s
      unfold diffDrift
      have h := (((hasDerivAt_id Ns).div_const (Tfn Ds)).mul_const (1 - θfn (Tfn Ds))).sub_const
        (γ * Ds)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
        (by rw [hθz]; ring)
    · -- ∂(diffDrift)/∂D = -γ (1 + D_s T' (θ' + 1 / T_s))
      unfold diffDrift
      have hθcomp : HasDerivAt (fun D => 1 - θfn (Tfn D)) (0 - θ' * T') Ds :=
        (hasDerivAt_const Ds (1 : ℝ)).sub (hθ'.comp Ds hT')
      have hinv : HasDerivAt (fun D => Ns / Tfn D) (Ns * (-T' / Tfn Ds ^ 2)) Ds := by
        have hi := (hT'.inv hTs_ne).const_mul Ns
        exact hi.congr_of_eventuallyEq (Filter.Eventually.of_forall fun D => by
          simp [div_eq_mul_inv])
      have hprod := (hinv.mul hθcomp).sub ((hasDerivAt_id Ds).const_mul γ)
      refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      rw [hθz, sub_zero, mul_one]
      have hNs_eq : Ns = γ * Ds * Tfn Ds := by
        field_simp [hTs_ne] at hbal; linarith
      rw [hNs_eq]
      field_simp [hTs_ne]
      ring
    · -- det(J) = -(J12 * J21) > 0 ↔ θ' * T' < 0
      have hfac : 0 < γ * Ds / Tfn Ds := by positivity
      have hEq : -(γ * Ds * θ' * T' * (1 / Tfn Ds)) = -(γ * Ds / Tfn Ds) * (θ' * T') := by ring
      rw [hEq]
      constructor <;> intro h <;> nlinarith
    · -- tr(J) = J22 < 0 ↔ -1 < D_s * T' * (θ' + 1 / T_s)
      constructor <;> intro h <;> nlinarith
  · intro γ Ds Ts T' θ' hγ hDs hTs
    refine ⟨?_, ?_, ?_⟩
    · -- DR topology: T' < 0, θ' > 0
      intro hTneg hθpos
      have hsum : 0 < θ' + 1 / Ts := by positivity
      have hden : 0 < Ds * (θ' + 1 / Ts) := mul_pos hDs hsum
      constructor
      · intro hgt
        have hmul := (div_lt_iff₀ hden).mp hgt
        nlinarith
      · intro htr
        have h1 : 1 + Ds * T' * (θ' + 1 / Ts) < 0 := by nlinarith
        rw [div_lt_iff₀ hden]
        nlinarith
    · -- RD gentle switch: T' > 0, θ' < 0, -θ' ≤ 1/T_s
      intro hTpos _hθneg hgentle
      have hsum : 0 ≤ θ' + 1 / Ts := by linarith
      have hprod : 0 ≤ Ds * T' * (θ' + 1 / Ts) := by positivity
      exact ⟨by nlinarith, by linarith⟩
    · -- RD steep switch: T' > 0, θ' < 0, 1/T_s < -θ'
      intro hTpos _hθneg hsteep
      have hgap : 0 < -θ' - 1 / Ts := by linarith
      have hden : 0 < Ds * (-θ' - 1 / Ts) := mul_pos hDs hgap
      constructor
      · intro hgt
        have hmul := (div_lt_iff₀ hden).mp hgt
        nlinarith
      · intro htr
        have h1 : 1 + Ds * T' * (θ' + 1 / Ts) < 0 := by nlinarith
        rw [div_lt_iff₀ hden]
        nlinarith

/- Equations (2)–(7), (17)–(21), mutant rejection and two-compartment feedback, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12864836.1/PMC12864836.1.xml -/

theorem solution_rescale (N T t g D : ℝ) (hT : 0<T) (ht : t<1) :
    (N/T*t)/((1-t)/T)=N*(t/(1-t)) ∧
    (N/T*(1-t)-g*D)/((1-t)/T)=N-g*D*T/(1-t) := by
  have hs := sub_pos.mpr ht
  constructor <;> field_simp

theorem solution_energy (N f H : ℝ) (h : 0<N) :
    (1-1/N)*cycleForce N f-f*(N-H)=f*(H-1) := by
  unfold cycleForce
  field_simp
  ring

theorem solution_offspring_timing (p a b : ℝ) (hp : 0 < p) (h : a < b) :
    2*p*a < 2*p*b := mul_lt_mul_of_pos_left h (by positivity)

end BioProblems.Proofs.StemCellCycleCriticality
