import BioProblems.Statements.AmyloidBetaCalciumSaturation

/-!
# Verified Proofs for Amyloid-β Intracellular Calcium Conservation & PMCA Saturation

Machine-checked Lean 4 proofs for Latulippe J, Lotito D & Murby D (2018), *PLoS ONE* 13(8):e0202503
(`PMC6105003`):
1. Exact cytosol–ER total calcium conservation, unique closed-form basal equilibrium `c*(p, a)`,
   strict monotonicity in `a`, and PMCA saturation blow-up for `a ≥ a_crit(p)`
   (`solution_calcium_conservation_and_saturation_singularity`).
2. Bidirectional SERCA reversal, strict monotonicity, `< 1 / K_3` saturation bound, and unique
   positive ER equilibrium `c_e* ∈ (c*, c*/K_1)` (`solution_serca_and_er_equilibrium`).
3. Exact analytical audit of Eq. (17) RyR open-channel rate `k_3(c, a)` showing `∂k_3/∂a < 0`
   and rising `EC₅₀(a) = k_d + k_α a` (`solution_ryr_sensitivity_direction_analysis`).
-/

namespace BioProblems.Proofs.AmyloidBetaCalciumSaturation

open BioProblems.Statements.AmyloidBetaCalciumSaturation

private lemma jIn_pos {q : CalciumABParams} (hq : q.IsPos) {p a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) :
    0 < jIn q p a := by
  rcases hq with ⟨_, ha1, ha2, hkβ, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold jIn
  have h1 : 0 ≤ q.a2 * p := mul_nonneg (le_of_lt ha2) hp
  have h2 : 0 ≤ q.kβ * a ^ q.m := mul_nonneg (le_of_lt hkβ) (pow_nonneg ha q.m)
  linarith

private lemma jPM_lt_Vpm {q : CalciumABParams} (hq : q.IsPos) (c : ℝ) :
    jPM q c < q.Vpm := by
  rcases hq with ⟨_, _, _, _, _, hVpm, hKpm, _, _, _, _, _, _, _, _, _⟩
  unfold jPM
  have hKsq : 0 < q.Kpm ^ 2 := sq_pos_of_pos hKpm
  have hden : 0 < q.Kpm ^ 2 + c ^ 2 := by nlinarith [sq_nonneg c]
  rw [div_lt_iff₀ hden]
  nlinarith

theorem solution_calcium_conservation_and_saturation_singularity :
    TargetCalciumConservationAndSaturationSingularity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq p a jER c ce
    have hγ_ne : q.γ ≠ 0 := ne_of_gt hq.1
    unfold dCytDt dERDt
    field_simp [hγ_ne]
    ring
  · intro q hq p a hp ha
    have hJin : 0 < jIn q p a := jIn_pos hq hp ha
    rcases hq with ⟨_, _, _, _, _, hVpm, hKpm, _, _, _, _, _, _, _, _, _⟩
    have hEq_eval : jIn q p a < q.Vpm →
        0 < basalCaEq q p a ∧ jIn q p a - jPM q (basalCaEq q p a) = 0 := by
      intro hlt
      have hdiff_pos : 0 < q.Vpm - jIn q p a := by linarith
      have hrat_pos : 0 < jIn q p a / (q.Vpm - jIn q p a) := div_pos hJin hdiff_pos
      have hpos : 0 < basalCaEq q p a := by
        unfold basalCaEq
        exact mul_pos hKpm (Real.sqrt_pos.mpr hrat_pos)
      refine ⟨hpos, ?_⟩
      unfold basalCaEq jPM
      have hsq : (q.Kpm * Real.sqrt (jIn q p a / (q.Vpm - jIn q p a))) ^ 2 =
          q.Kpm ^ 2 * (jIn q p a / (q.Vpm - jIn q p a)) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hrat_pos)]
      rw [hsq]
      have hK_ne : q.Kpm ≠ 0 := ne_of_gt hKpm
      have hV_ne : q.Vpm ≠ 0 := ne_of_gt hVpm
      have hdiff_ne : q.Vpm - jIn q p a ≠ 0 := ne_of_gt hdiff_pos
      have hden_ne : q.Kpm ^ 2 + q.Kpm ^ 2 * (jIn q p a / (q.Vpm - jIn q p a)) ≠ 0 := by
        have : 0 < q.Kpm ^ 2 + q.Kpm ^ 2 * (jIn q p a / (q.Vpm - jIn q p a)) := by
          have : 0 < q.Kpm ^ 2 := sq_pos_of_pos hKpm
          nlinarith
        exact ne_of_gt this
      field_simp [hK_ne, hV_ne, hdiff_ne, hden_ne]
      ring
    constructor
    · constructor
      · rintro ⟨c, _, hc⟩
        have hlt : jPM q c < q.Vpm := jPM_lt_Vpm
          ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
            hVpm, hKpm, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption, by assumption⟩ c
        linarith
      · intro hlt
        exact ⟨basalCaEq q p a, le_of_lt (hEq_eval hlt).1, (hEq_eval hlt).2⟩
    · intro hlt
      refine ⟨(hEq_eval hlt).1, (hEq_eval hlt).2, ?_⟩
      intro c hc hzero
      have hdiff_pos : 0 < q.Vpm - jIn q p a := by linarith
      have hden_pos : 0 < q.Kpm ^ 2 + c ^ 2 := by nlinarith [sq_pos_of_pos hKpm, sq_nonneg c]
      have hpm_eq : q.Vpm * c ^ 2 / (q.Kpm ^ 2 + c ^ 2) = jIn q p a := by
        unfold jPM at hzero; linarith
      rw [div_eq_iff (ne_of_gt hden_pos)] at hpm_eq
      have hcsq : c ^ 2 = basalCaEq q p a ^ 2 := by
        unfold basalCaEq
        have hrat_pos : 0 < jIn q p a / (q.Vpm - jIn q p a) := div_pos hJin hdiff_pos
        rw [mul_pow, Real.sq_sqrt (le_of_lt hrat_pos)]
        have hdiff_ne : q.Vpm - jIn q p a ≠ 0 := ne_of_gt hdiff_pos
        field_simp [hdiff_ne]
        linarith
      have hb_nonneg : 0 ≤ basalCaEq q p a := le_of_lt (hEq_eval hlt).1
      nlinarith
  · intro q hq p a1 a2 hp ha1 ha12 hlt2
    have hJ1 : 0 < jIn q p a1 := jIn_pos hq hp ha1
    rcases hq with ⟨_, _, _, hkβ, hm, hVpm, hKpm, _, _, _, _, _, _, _, _, _⟩
    have hJ_lt : jIn q p a1 < jIn q p a2 := by
      unfold jIn
      have hpow : a1 ^ q.m < a2 ^ q.m := pow_lt_pow_left₀ ha12 ha1 (by omega)
      nlinarith
    have hdiff1 : 0 < q.Vpm - jIn q p a1 := by linarith
    have hdiff2 : 0 < q.Vpm - jIn q p a2 := by linarith
    have hrat_lt : jIn q p a1 / (q.Vpm - jIn q p a1) < jIn q p a2 / (q.Vpm - jIn q p a2) := by
      rw [div_lt_div_iff₀ hdiff1 hdiff2]
      nlinarith
    unfold basalCaEq
    exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (le_of_lt (div_pos hJ1 hdiff1)) hrat_lt) hKpm
  · intro q hq p a hp hsub ha_ge c _
    have hpm_lt : jPM q c < q.Vpm := jPM_lt_Vpm hq c
    rcases hq with ⟨_, _, _, hkβ, hm, _, _, _, _, _, _, _, _, _, _, _⟩
    have hbase_pos : 0 < (q.Vpm - q.a1 - q.a2 * p) / q.kβ := div_pos (by linarith) hkβ
    have hac_nonneg : 0 ≤ aCrit q p := by
      unfold aCrit
      exact Real.rpow_nonneg (le_of_lt hbase_pos) _
    have hpow_ge : (aCrit q p) ^ q.m ≤ a ^ q.m := pow_le_pow_left₀ hac_nonneg ha_ge q.m
    have hac_pow : (aCrit q p) ^ q.m = (q.Vpm - q.a1 - q.a2 * p) / q.kβ := by
      unfold aCrit
      rw [← Real.rpow_natCast _ q.m, ← Real.rpow_mul (le_of_lt hbase_pos)]
      have hm_ne : (q.m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [one_div_mul_cancel hm_ne, Real.rpow_one]
    have hJin_ge : q.Vpm ≤ jIn q p a := by
      unfold jIn
      have hk_mul : q.kβ * ((q.Vpm - q.a1 - q.a2 * p) / q.kβ) ≤ q.kβ * a ^ q.m := by
        rw [← hac_pow]
        exact mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hkβ)
      have hsimp : q.kβ * ((q.Vpm - q.a1 - q.a2 * p) / q.kβ) = q.Vpm - q.a1 - q.a2 * p :=
        mul_div_cancel₀ _ (ne_of_gt hkβ)
      linarith
    linarith

private lemma serca_denom_pos {q : CalciumABParams} (hq : q.IsPos) {c ce : ℝ}
    (hc : 0 ≤ c) (hce : 0 ≤ ce) :
    0 < q.K2 + q.K3 * c + q.K4 * ce + q.K5 * c * ce := by
  rcases hq with ⟨_, _, _, _, _, _, _, _, hK2, hK3, hK4, hK5, _, _, _, _⟩
  have h1 : 0 ≤ q.K3 * c := mul_nonneg (le_of_lt hK3) hc
  have h2 : 0 ≤ q.K4 * ce := mul_nonneg (le_of_lt hK4) hce
  have h3 : 0 ≤ q.K5 * c * ce := mul_nonneg (mul_nonneg (le_of_lt hK5) hc) hce
  linarith

private lemma jSERCA_strictAnti_ce {q : CalciumABParams} (hq : q.IsPos)
    {c ce1 ce2 : ℝ} (hc : 0 ≤ c) (hce1 : 0 ≤ ce1) (h12 : ce1 < ce2) :
    jSERCA q c ce2 < jSERCA q c ce1 := by
  have hd1 : 0 < q.K2 + q.K3 * c + q.K4 * ce1 + q.K5 * c * ce1 := serca_denom_pos hq hc hce1
  have hd2 : 0 < q.K2 + q.K3 * c + q.K4 * ce2 + q.K5 * c * ce2 :=
    serca_denom_pos hq hc (by linarith)
  rcases hq with ⟨_, _, _, _, _, _, _, hK1, hK2, hK3, hK4, hK5, _, _, _, _⟩
  unfold jSERCA
  rw [div_lt_div_iff₀ hd2 hd1]
  have hdiff :
      (c - q.K1 * ce1) * (q.K2 + q.K3 * c + q.K4 * ce2 + q.K5 * c * ce2) -
        (c - q.K1 * ce2) * (q.K2 + q.K3 * c + q.K4 * ce1 + q.K5 * c * ce1) =
      (ce2 - ce1) * (q.K1 * q.K2 + (q.K1 * q.K3 + q.K4) * c + q.K5 * c ^ 2) := by ring
  have hfac_pos : 0 < q.K1 * q.K2 + (q.K1 * q.K3 + q.K4) * c + q.K5 * c ^ 2 := by
    have ha : 0 < q.K1 * q.K2 := mul_pos hK1 hK2
    have hb : 0 ≤ (q.K1 * q.K3 + q.K4) * c := mul_nonneg (by nlinarith) hc
    have hc2 : 0 ≤ q.K5 * c ^ 2 := mul_nonneg (le_of_lt hK5) (sq_nonneg c)
    linarith
  have hpos : 0 < (ce2 - ce1) * (q.K1 * q.K2 + (q.K1 * q.K3 + q.K4) * c + q.K5 * c ^ 2) :=
    mul_pos (by linarith) hfac_pos
  linarith

theorem solution_serca_and_er_equilibrium : TargetSERCAAndEREquilibrium := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq c ce hc hce
    have hd : 0 < q.K2 + q.K3 * c + q.K4 * ce + q.K5 * c * ce := serca_denom_pos hq hc hce
    rcases hq with ⟨_, _, _, _, _, _, _, hK1, hK2, hK3, hK4, hK5, _, _, _, _⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold jSERCA
      rw [div_pos_iff_of_pos_right hd]
      constructor <;> intro h <;> linarith
    · unfold jSERCA
      rw [div_eq_zero_iff]
      constructor
      · intro h
        rcases h with h1 | h2
        · linarith
        · linarith
      · intro h
        exact Or.inl (by linarith)
    · unfold jSERCA
      rw [div_lt_div_iff₀ hd hK3]
      have h1 : 0 ≤ q.K4 * ce := mul_nonneg (le_of_lt hK4) hce
      have h2 : 0 ≤ q.K5 * c * ce := mul_nonneg (mul_nonneg (le_of_lt hK5) hc) hce
      have h3 : 0 ≤ q.K1 * ce * q.K3 := mul_nonneg (mul_nonneg (le_of_lt hK1) hce) (le_of_lt hK3)
      linarith
  · intro q hq c1 c2 ce hc1 h12 hce
    have hd1 : 0 < q.K2 + q.K3 * c1 + q.K4 * ce + q.K5 * c1 * ce := serca_denom_pos hq hc1 hce
    have hd2 : 0 < q.K2 + q.K3 * c2 + q.K4 * ce + q.K5 * c2 * ce :=
      serca_denom_pos hq (by linarith) hce
    rcases hq with ⟨_, _, _, _, _, _, _, hK1, hK2, hK3, hK4, hK5, _, _, _, _⟩
    unfold jSERCA
    rw [div_lt_div_iff₀ hd1 hd2]
    have hdiff :
        (c2 - q.K1 * ce) * (q.K2 + q.K3 * c1 + q.K4 * ce + q.K5 * c1 * ce) -
          (c1 - q.K1 * ce) * (q.K2 + q.K3 * c2 + q.K4 * ce + q.K5 * c2 * ce) =
        (c2 - c1) * (q.K2 + (q.K4 + q.K1 * q.K3) * ce + q.K1 * q.K5 * ce ^ 2) := by ring
    have hfac_pos : 0 < q.K2 + (q.K4 + q.K1 * q.K3) * ce + q.K1 * q.K5 * ce ^ 2 := by
      have ha : 0 ≤ (q.K4 + q.K1 * q.K3) * ce := mul_nonneg (by nlinarith) hce
      have hb : 0 ≤ q.K1 * q.K5 * ce ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg ce)
      linarith
    have hpos : 0 < (c2 - c1) * (q.K2 + (q.K4 + q.K1 * q.K3) * ce + q.K1 * q.K5 * ce ^ 2) :=
      mul_pos (by linarith) hfac_pos
    linarith
  · intro q hq c ce1 ce2 hc hce1 h12
    exact jSERCA_strictAnti_ce hq hc hce1 h12
  · intro q hq hK1_lt G c hG hc
    have hK1_pos : 0 < q.K1 := hq.2.2.2.2.2.2.2.1
    have hlt_end : c < c / q.K1 := by
      rw [lt_div_iff₀ hK1_pos]
      nlinarith
    let F : ℝ → ℝ := fun ce => G * (ce - c) - jSERCA q c ce
    have hF_mono : StrictMonoOn F (Set.Icc c (c / q.K1)) := by
      intro x hx y hy hxy
      dsimp only [F]
      have hserca : jSERCA q c y < jSERCA q c x :=
        jSERCA_strictAnti_ce hq (le_of_lt hc) (by linarith [hx.1]) hxy
      nlinarith
    have hF_cont : ContinuousOn F (Set.Icc c (c / q.K1)) := by
      refine ContinuousOn.sub ?_ ?_
      · exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      · unfold jSERCA
        refine ContinuousOn.div ?_ ?_ ?_
        · exact (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
        · exact (((continuous_const.add continuous_const).add (continuous_const.mul continuous_id)).add
            (continuous_const.mul continuous_id)).continuousOn
        · intro x hx
          exact ne_of_gt (serca_denom_pos hq (le_of_lt hc) (by linarith [hx.1]))
    have hFc_neg : F c < 0 := by
      dsimp only [F]
      unfold jSERCA
      have hd : 0 < q.K2 + q.K3 * c + q.K4 * c + q.K5 * c * c :=
        serca_denom_pos hq (le_of_lt hc) (le_of_lt hc)
      have hnum : 0 < c - q.K1 * c := by nlinarith
      have hpos : 0 < (c - q.K1 * c) / (q.K2 + q.K3 * c + q.K4 * c + q.K5 * c * c) :=
        div_pos hnum hd
      linarith
    have hFend_pos : 0 < F (c / q.K1) := by
      dsimp only [F]
      unfold jSERCA
      have hnum0 : c - q.K1 * (c / q.K1) = 0 := by
        rw [mul_div_cancel₀ _ (ne_of_gt hK1_pos)]; ring
      rw [hnum0, zero_div, sub_zero]
      exact mul_pos hG (by linarith)
    have hmem : (0 : ℝ) ∈ Set.Icc (F c) (F (c / q.K1)) := ⟨le_of_lt hFc_neg, le_of_lt hFend_pos⟩
    obtain ⟨ce, hce_mem, hFce⟩ := intermediate_value_Icc (le_of_lt hlt_end) hF_cont hmem
    have hce_gt : c < ce := by
      rcases lt_or_eq_of_le hce_mem.1 with h | h
      · exact h
      · subst h; linarith
    have hce_lt : ce < c / q.K1 := by
      rcases lt_or_eq_of_le hce_mem.2 with h | h
      · exact h
      · subst h; linarith
    refine ⟨ce, ⟨hce_gt, hce_lt, by dsimp only [F] at hFce; linarith⟩, ?_⟩
    rintro ce' ⟨h1, h2, heq⟩
    have hFce' : F ce' = 0 := by dsimp only [F]; linarith
    have hmem' : ce' ∈ Set.Icc c (c / q.K1) := ⟨le_of_lt h1, le_of_lt h2⟩
    exact hF_mono.injOn hmem' hce_mem (hFce'.trans hFce.symm)

theorem solution_ryr_sensitivity_direction_analysis : TargetRyRSensitivityDirectionAnalysis := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq c a hc ha
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hk2, hkd, hkα⟩
    have hbase : 0 < q.kd + q.kα * a := by nlinarith
    have hc3 : 0 < c ^ 3 := pow_pos hc 3
    have hb3 : 0 < (q.kd + q.kα * a) ^ 3 := pow_pos hbase 3
    have hden : 0 < (q.kd + q.kα * a) ^ 3 + c ^ 3 := by linarith
    have hden_ne : (q.kd + q.kα * a) ^ 3 + c ^ 3 ≠ 0 := ne_of_gt hden
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold ryrRate
      have hpos : 0 < q.k2 * c ^ 3 / ((q.kd + q.kα * a) ^ 3 + c ^ 3) :=
        div_pos (mul_pos hk2 hc3) hden
      linarith
    · unfold ryrRate
      have hlt : q.k2 * c ^ 3 / ((q.kd + q.kα * a) ^ 3 + c ^ 3) < q.k2 := by
        rw [div_lt_iff₀ hden]
        nlinarith
      linarith
    · have hlin : HasDerivAt (fun x : ℝ => q.kd + q.kα * x) q.kα a := by
        simpa using ((hasDerivAt_id' a).const_mul q.kα).const_add q.kd
      have hcube : HasDerivAt (fun x : ℝ => (q.kd + q.kα * x) ^ 3)
          (3 * (q.kd + q.kα * a) ^ 2 * q.kα) a := by
        simpa [Function.comp_def] using (hasDerivAt_pow 3 (q.kd + q.kα * a)).comp a hlin
      have hdenom : HasDerivAt (fun x : ℝ => (q.kd + q.kα * x) ^ 3 + c ^ 3)
          (3 * (q.kd + q.kα * a) ^ 2 * q.kα) a :=
        hcube.add_const (c ^ 3)
      have hdiv : HasDerivAt (fun x : ℝ => q.k2 * c ^ 3 / ((q.kd + q.kα * x) ^ 3 + c ^ 3))
          ((0 * ((q.kd + q.kα * a) ^ 3 + c ^ 3) -
            q.k2 * c ^ 3 * (3 * (q.kd + q.kα * a) ^ 2 * q.kα)) /
              ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2) a :=
        (hasDerivAt_const a (q.k2 * c ^ 3)).div hdenom hden_ne
      have hfull : HasDerivAt (ryrRate q c)
          ((0 * ((q.kd + q.kα * a) ^ 3 + c ^ 3) -
            q.k2 * c ^ 3 * (3 * (q.kd + q.kα * a) ^ 2 * q.kα)) /
              ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2) a :=
        hdiv.const_add q.k1
      have hval :
          (0 * ((q.kd + q.kα * a) ^ 3 + c ^ 3) -
            q.k2 * c ^ 3 * (3 * (q.kd + q.kα * a) ^ 2 * q.kα)) /
              ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2 =
          -(3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2) /
            ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2 := by ring
      rw [hval] at hfull
      exact hfull
    · have hnum_pos : 0 < 3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2 :=
        mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hk2) hkα) hc3) (sq_pos_of_pos hbase)
      have hden_sq : 0 < ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2 := sq_pos_of_pos hden
      have : -(3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2) /
          ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2 =
          -((3 * q.k2 * q.kα * c ^ 3 * (q.kd + q.kα * a) ^ 2) /
            ((q.kd + q.kα * a) ^ 3 + c ^ 3) ^ 2) := by ring
      rw [this]
      linarith [div_pos hnum_pos hden_sq]
  · intro q hq c a1 a2 hc ha1 ha12
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hk2, hkd, hkα⟩
    have hb1 : 0 < q.kd + q.kα * a1 := by nlinarith
    have hb_lt : q.kd + q.kα * a1 < q.kd + q.kα * a2 := by nlinarith
    have hpow_lt : (q.kd + q.kα * a1) ^ 3 < (q.kd + q.kα * a2) ^ 3 :=
      pow_lt_pow_left₀ hb_lt (le_of_lt hb1) (by norm_num)
    have hd1 : 0 < (q.kd + q.kα * a1) ^ 3 + c ^ 3 := by
      have : 0 < c ^ 3 := pow_pos hc 3
      linarith [pow_pos hb1 3]
    have hd2 : 0 < (q.kd + q.kα * a2) ^ 3 + c ^ 3 := by linarith
    unfold ryrRate
    have hdiv : q.k2 * c ^ 3 / ((q.kd + q.kα * a2) ^ 3 + c ^ 3) <
        q.k2 * c ^ 3 / ((q.kd + q.kα * a1) ^ 3 + c ^ 3) := by
      rw [div_lt_div_iff₀ hd2 hd1]
      have : 0 < q.k2 * c ^ 3 := mul_pos hk2 (pow_pos hc 3)
      nlinarith
    linarith
  · intro q hq a ha
    rcases hq with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hkd, hkα⟩
    have hb : 0 < q.kd + q.kα * a := by nlinarith
    have hb3_ne : (q.kd + q.kα * a) ^ 3 ≠ 0 := ne_of_gt (pow_pos hb 3)
    unfold ryrRate
    have hsum : (q.kd + q.kα * a) ^ 3 + (q.kd + q.kα * a) ^ 3 = 2 * (q.kd + q.kα * a) ^ 3 := by ring
    rw [hsum]
    field_simp [hb3_ne]

end BioProblems.Proofs.AmyloidBetaCalciumSaturation
