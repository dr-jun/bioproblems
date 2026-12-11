import BioProblems.Statements.AlphaFoldMetainference

/-!
# Verified Proofs for AlphaFold-Metainference

Machine-checked Lean 4 proofs for Brotzakis, Zhang, Murtada & Vendruscolo (2025),
*Nature Communications* 16:1632 (`PMC11829000`):
1. 64-bin distogram mean range, Koenig–Huygens identity, Bhatia–Davis & Popoviciu variance
   bounds with sharpness (`solution_distogram_moments_and_popoviciu`).
2. Gaussian Metainference likelihood positivity, peak optimality, `-k_B T log p` bridge,
   restraint-energy strict convexity & harmonic force derivatives, multi-replica non-negativity,
   and SAXS KL-divergence Gibbs inequality (`solution_metainference_likelihood_energy_and_kl`).
3. Proof of the printed Eq. (6) sign erratum with counterexample in `[0.0001, 10]`, restoring
   penalty of the sign-corrected scale-Jeffreys energy, and exact two-regime variance-pooling
   tradeoff between `σ_B^2` and `σ_SEM^2` (`solution_variance_pooling_and_eq6_erratum`).
-/

namespace BioProblems.Proofs.AlphaFoldMetainference

open BioProblems.Statements.AlphaFoldMetainference

/-! ### Auxiliary lemmas -/

private lemma afBinCenter_bounds (b : Fin 64) :
    dMin ≤ afBinCenter b ∧ afBinCenter b ≤ dMax := by
  have hb0 : (0 : ℝ) ≤ (b : ℕ) := Nat.cast_nonneg _
  have hb63 : ((b : ℕ) : ℝ) ≤ 63 := by
    exact_mod_cast Nat.le_pred_of_lt b.isLt
  unfold afBinCenter dMin dMax binWidth
  constructor <;> linarith

private lemma log_le_sub_one_eq_iff {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x - 1 ∧ (Real.log x = x - 1 ↔ x = 1) := by
  refine ⟨Real.log_le_sub_one_of_pos hx, ?_⟩
  constructor
  · intro heq
    by_contra hne
    have hsub : x - 1 ≠ 0 := sub_ne_zero.mpr hne
    have hlt : (x - 1) + 1 < Real.exp (x - 1) := Real.add_one_lt_exp hsub
    rw [← heq, Real.exp_log hx] at hlt
    linarith
  · intro h1
    rw [h1, Real.log_one]
    ring

private noncomputable def pExt (b : Fin 64) : ℝ :=
  if b = ⟨0, by decide⟩ ∨ b = ⟨63, by decide⟩ then 1 / 2 else 0

private lemma sum_pExt (f : Fin 64 → ℝ) :
    (∑ b : Fin 64, f b * pExt b) =
      (f ⟨0, by decide⟩ + f ⟨63, by decide⟩) / 2 := by
  let b0 : Fin 64 := ⟨0, by decide⟩
  let b63 : Fin 64 := ⟨63, by decide⟩
  have hb0_mem : b0 ∈ (Finset.univ : Finset (Fin 64)) := Finset.mem_univ b0
  have hb63_ne : b63 ≠ b0 := by decide
  have hb63_mem : b63 ∈ (Finset.univ : Finset (Fin 64)).erase b0 :=
    Finset.mem_erase.mpr ⟨hb63_ne, Finset.mem_univ b63⟩
  rw [← Finset.add_sum_erase Finset.univ (fun b => f b * pExt b) hb0_mem]
  rw [← Finset.add_sum_erase (Finset.univ.erase b0) (fun b => f b * pExt b) hb63_mem]
  have hrest : ∑ b ∈ (Finset.univ.erase b0).erase b63, f b * pExt b = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have hne63 : b ≠ b63 := (Finset.mem_erase.mp hb).1
    have hne0 : b ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
    have hp0 : pExt b = 0 := by
      unfold pExt
      exact if_neg (fun h => h.elim hne0 hne63)
    rw [hp0, mul_zero]
  rw [hrest, add_zero]
  have hp0 : pExt b0 = 1 / 2 := by unfold pExt; exact if_pos (Or.inl rfl)
  have hp63 : pExt b63 = 1 / 2 := by unfold pExt; exact if_pos (Or.inr rfl)
  rw [hp0, hp63]
  ring

/-! ### Target 1: 64-Bin Distogram Moments & Popoviciu Variance Bound -/

theorem solution_distogram_moments_and_popoviciu :
    TargetDistogramMomentsAndPopoviciu := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, afBinCenter_bounds⟩
    · unfold afBinCenter dMin binWidth; norm_num
    · unfold afBinCenter dMin dMax binWidth; norm_num
  · intro p ⟨hp_nonneg, hp_sum⟩
    set μ := distogramMean p
    have hμ_ge : dMin ≤ μ := by
      calc dMin = dMin * ∑ b : Fin 64, p b := by rw [hp_sum, mul_one]
        _ = ∑ b : Fin 64, dMin * p b := by rw [Finset.mul_sum]
        _ ≤ ∑ b : Fin 64, afBinCenter b * p b := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_right (afBinCenter_bounds b).1 (hp_nonneg b)
    have hμ_le : μ ≤ dMax := by
      calc μ = ∑ b : Fin 64, afBinCenter b * p b := rfl
        _ ≤ ∑ b : Fin 64, dMax * p b := by
            apply Finset.sum_le_sum
            intro b _
            exact mul_le_mul_of_nonneg_right (afBinCenter_bounds b).2 (hp_nonneg b)
        _ = dMax * ∑ b : Fin 64, p b := by rw [← Finset.mul_sum]
        _ = dMax := by rw [hp_sum, mul_one]
    have hKH : distogramVar p = (∑ b : Fin 64, (afBinCenter b) ^ 2 * p b) - μ ^ 2 := by
      unfold distogramVar
      change (∑ b : Fin 64, (afBinCenter b - μ) ^ 2 * p b) = _
      have hterm : ∀ b : Fin 64,
          (afBinCenter b - μ) ^ 2 * p b =
            (afBinCenter b) ^ 2 * p b - 2 * μ * (afBinCenter b * p b) + μ ^ 2 * p b := by
        intro b; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change (∑ b : Fin 64, (afBinCenter b) ^ 2 * p b) - 2 * μ * μ + μ ^ 2 * (∑ b : Fin 64, p b) = _
      rw [hp_sum]
      ring
    have hvar_nonneg : 0 ≤ distogramVar p := by
      unfold distogramVar
      exact Finset.sum_nonneg fun b _ => mul_nonneg (sq_nonneg _) (hp_nonneg b)
    have hvar_zero :
        distogramVar p = 0 ↔ ∀ b : Fin 64, p b = 0 ∨ afBinCenter b = μ := by
      unfold distogramVar
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (sq_nonneg _) (hp_nonneg b))]
      constructor
      · intro h b
        have hb := h b (Finset.mem_univ b)
        rcases mul_eq_zero.mp hb with hsq | hp0
        · right
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · left; exact hp0
      · intro h b _
        rcases h b with hp0 | hbd
        · rw [hp0, mul_zero]
        · rw [hbd, sub_self, zero_pow (by norm_num), zero_mul]
    have hBD : distogramVar p ≤ (dMax - μ) * (μ - dMin) := by
      have hnonneg :
          0 ≤ ∑ b : Fin 64, (dMax - afBinCenter b) * (afBinCenter b - dMin) * p b := by
        apply Finset.sum_nonneg
        intro b _
        have ⟨hlo, hhi⟩ := afBinCenter_bounds b
        exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (hp_nonneg b)
      have hexp :
          (∑ b : Fin 64, (dMax - afBinCenter b) * (afBinCenter b - dMin) * p b) =
            (dMax + dMin) * μ - (∑ b : Fin 64, (afBinCenter b) ^ 2 * p b) - dMax * dMin := by
        have hpt : ∀ b : Fin 64,
            (dMax - afBinCenter b) * (afBinCenter b - dMin) * p b =
              (dMax + dMin) * (afBinCenter b * p b) -
                (afBinCenter b) ^ 2 * p b - (dMax * dMin) * p b := by
          intro b; ring
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        change (dMax + dMin) * μ - (∑ b : Fin 64, (afBinCenter b) ^ 2 * p b) -
          (dMax * dMin) * (∑ b : Fin 64, p b) = _
        rw [hp_sum, mul_one]
      linarith
    have hPop : distogramVar p ≤ (dMax - dMin) ^ 2 / 4 := by
      have hsq : 0 ≤ (μ - (dMax + dMin) / 2) ^ 2 := sq_nonneg _
      nlinarith
    have hStd : distogramStd p ≤ (dMax - dMin) / 2 := by
      unfold distogramStd
      have hhalf_nonneg : 0 ≤ (dMax - dMin) / 2 := by unfold dMax dMin; norm_num
      have hsq : distogramVar p ≤ ((dMax - dMin) / 2) ^ 2 := by linarith
      calc Real.sqrt (distogramVar p)
          ≤ Real.sqrt (((dMax - dMin) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (dMax - dMin) / 2 := Real.sqrt_sq hhalf_nonneg
    exact ⟨hμ_ge, hμ_le, hKH, hvar_nonneg, hvar_zero, hBD, hPop, hStd⟩
  · refine ⟨pExt, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro b
        unfold pExt
        split_ifs <;> norm_num
      · have h := sum_pExt (fun _ => (1 : ℝ))
        simpa using h
    · unfold distogramMean
      rw [sum_pExt afBinCenter]
      unfold afBinCenter dMin binWidth
      norm_num
    · have hmean : distogramMean pExt = 12 := by
        unfold distogramMean
        rw [sum_pExt afBinCenter]
        unfold afBinCenter dMin binWidth
        norm_num
      unfold distogramVar
      rw [hmean, sum_pExt (fun b => (afBinCenter b - 12) ^ 2)]
      unfold afBinCenter dMin dMax binWidth
      norm_num
    · have hvar : distogramVar pExt = (dMax - dMin) ^ 2 / 4 := by
        have hmean : distogramMean pExt = 12 := by
          unfold distogramMean
          rw [sum_pExt afBinCenter]
          unfold afBinCenter dMin binWidth
          norm_num
        unfold distogramVar
        rw [hmean, sum_pExt (fun b => (afBinCenter b - 12) ^ 2)]
        unfold afBinCenter dMin dMax binWidth
        norm_num
      unfold distogramStd
      rw [hvar]
      have hhalf : 0 ≤ (dMax - dMin) / 2 := by unfold dMax dMin; norm_num
      have hsq : (dMax - dMin) ^ 2 / 4 = ((dMax - dMin) / 2) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hhalf]

/-! ### Target 2: Gaussian Likelihood, Energy Convexity & SAXS KL Divergence -/

theorem solution_metainference_likelihood_energy_and_kl :
    TargetMetainferenceLikelihoodEnergyAndKL := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro kBT res sB sSEM hkBT hv
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hCpos : 0 < 1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (sB ^ 2 + sSEM ^ 2)) :=
      div_pos one_pos (mul_pos (Real.sqrt_pos.mpr h2pi) (Real.sqrt_pos.mpr hv))
    have hpos : 0 < gaussianLikelihood res sB sSEM := by
      unfold gaussianLikelihood
      exact mul_pos hCpos (Real.exp_pos _)
    have hpeak : gaussianLikelihood res sB sSEM ≤ gaussianLikelihood 0 sB sSEM := by
      unfold gaussianLikelihood
      have hexp_le : Real.exp (-(1 / 2) * (res ^ 2 / (sB ^ 2 + sSEM ^ 2))) ≤
          Real.exp (-(1 / 2) * ((0 : ℝ) ^ 2 / (sB ^ 2 + sSEM ^ 2))) := by
        apply Real.exp_le_exp.mpr
        have hq : 0 ≤ res ^ 2 / (sB ^ 2 + sSEM ^ 2) := div_nonneg (sq_nonneg _) (le_of_lt hv)
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero]
        linarith
      exact mul_le_mul_of_nonneg_left hexp_le (le_of_lt hCpos)
    have hpeak_eq : gaussianLikelihood res sB sSEM = gaussianLikelihood 0 sB sSEM ↔ res = 0 := by
      unfold gaussianLikelihood
      constructor
      · intro h
        have hexp : Real.exp (-(1 / 2) * (res ^ 2 / (sB ^ 2 + sSEM ^ 2))) =
            Real.exp (-(1 / 2) * ((0 : ℝ) ^ 2 / (sB ^ 2 + sSEM ^ 2))) :=
          mul_left_cancel₀ (ne_of_gt hCpos) h
        have harg := Real.exp_injective hexp
        have hq : res ^ 2 / (sB ^ 2 + sSEM ^ 2) = 0 := by
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, mul_zero] at harg
          linarith
        have hsq : res ^ 2 = 0 := (div_eq_zero_iff.mp hq).resolve_right (ne_of_gt hv)
        exact sq_eq_zero_iff.mp hsq
      · intro h0; rw [h0]
    have hbridge :
        metainferenceNegLogLikelihood kBT res sB sSEM =
          dataRestraintEnergy kBT res sB sSEM +
            (kBT / 2) * Real.log (2 * Real.pi * (sB ^ 2 + sSEM ^ 2)) := by
      unfold metainferenceNegLogLikelihood gaussianLikelihood dataRestraintEnergy
      rw [Real.log_mul (ne_of_gt hCpos) (ne_of_gt (Real.exp_pos _))]
      rw [Real.log_exp]
      rw [← Real.sqrt_mul (le_of_lt h2pi)]
      rw [Real.log_div one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (mul_pos h2pi hv)))]
      rw [Real.log_one, zero_sub, Real.log_sqrt (le_of_lt (mul_pos h2pi hv))]
      ring
    exact ⟨hpos, hpeak, hpeak_eq, hbridge⟩
  · intro kBT sB sSEM hkBT hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro res
      unfold dataRestraintEnergy
      constructor
      · exact mul_nonneg (by linarith) (div_nonneg (sq_nonneg _) (le_of_lt hv))
      · constructor
        · intro h0
          have hq : res ^ 2 / (sB ^ 2 + sSEM ^ 2) = 0 :=
            (mul_eq_zero.mp h0).resolve_left (by linarith)
          exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hq).resolve_right (ne_of_gt hv))
        · intro h0; rw [h0]; norm_num
    · intro r1 r2 t
      unfold dataRestraintEnergy
      field_simp [ne_of_gt hv]
      ring
    · intro r1 r2 t ht0 ht1 hne
      have hid : dataRestraintEnergy kBT (t * r1 + (1 - t) * r2) sB sSEM =
          t * dataRestraintEnergy kBT r1 sB sSEM +
          (1 - t) * dataRestraintEnergy kBT r2 sB sSEM -
          (kBT / (2 * (sB ^ 2 + sSEM ^ 2))) * t * (1 - t) * (r1 - r2) ^ 2 := by
        unfold dataRestraintEnergy
        field_simp [ne_of_gt hv]
        ring
      rw [hid]
      have hdef : 0 < (kBT / (2 * (sB ^ 2 + sSEM ^ 2))) * t * (1 - t) * (r1 - r2) ^ 2 := by
        have h1 : 0 < kBT / (2 * (sB ^ 2 + sSEM ^ 2)) := div_pos hkBT (by linarith)
        have h2 : 0 < 1 - t := by linarith
        have h3 : 0 < (r1 - r2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
        positivity
      linarith
    · intro res
      constructor
      · unfold dataRestraintEnergy
        have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * res ^ (2 - 1)) res := hasDerivAt_pow 2 res
        have h2 := (h1.div_const (sB ^ 2 + sSEM ^ 2)).const_mul (kBT / 2)
        have hd : (kBT / 2) * (2 * res ^ (2 - 1) / (sB ^ 2 + sSEM ^ 2)) =
            kBT * res / (sB ^ 2 + sSEM ^ 2) := by
          simp only [Nat.reduceSub, pow_one]
          ring
        rw [← hd]
        exact h2
      · have h1 := ((hasDerivAt_id res).const_mul kBT).div_const (sB ^ 2 + sSEM ^ 2)
        have hd : kBT * 1 / (sB ^ 2 + sSEM ^ 2) = kBT / (sB ^ 2 + sSEM ^ 2) := by ring
        rw [← hd]
        exact h1
  · intro NR ND kBT res sB sSEM hkBT hv
    unfold totalRestraintEnergy
    have hinner : ∀ r : Fin NR,
        0 ≤ ∑ i : Fin ND, (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2) := fun r =>
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hv r i))
    constructor
    · exact mul_nonneg (by linarith) (Finset.sum_nonneg fun r _ => hinner r)
    · constructor
      · intro h0 r i
        have hsum0 : ∑ r : Fin NR, ∑ i : Fin ND, (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2) = 0 :=
          (mul_eq_zero.mp h0).resolve_left (by linarith)
        have hr0 : ∑ i : Fin ND, (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hinner r)).mp hsum0 r (Finset.mem_univ r)
        have hi0 : (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hv r i)))).mp hr0 i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi0).resolve_right (ne_of_gt (hv r i)))
      · intro h0
        have hsum0 : ∑ r : Fin NR, ∑ i : Fin ND, (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2) = 0 := by
          apply Finset.sum_eq_zero
          intro r _
          apply Finset.sum_eq_zero
          intro i _
          rw [h0 r i]
          simp
        rw [hsum0, mul_zero]
  · intro N P Q hP hQ hsumP hsumQ
    have hterm : ∀ i : Fin N, 0 ≤ P i * Real.log (P i / Q i) - (P i - Q i) := by
      intro i
      have hlog := (log_le_sub_one_eq_iff (div_pos (hQ i) (hP i))).1
      have hneg : Real.log (P i / Q i) = -Real.log (Q i / P i) := by
        rw [Real.log_div (ne_of_gt (hP i)) (ne_of_gt (hQ i)),
            Real.log_div (ne_of_gt (hQ i)) (ne_of_gt (hP i))]
        ring
      have hmul : P i * (1 - Q i / P i) ≤ P i * Real.log (P i / Q i) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hP i))
      have hsimp : P i * (1 - Q i / P i) = P i - Q i := by
        field_simp [ne_of_gt (hP i)]
      linarith
    have hdiff : klDivergence P Q = ∑ i : Fin N, (P i * Real.log (P i / Q i) - (P i - Q i)) := by
      unfold klDivergence
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumP, hsumQ, sub_self, sub_zero]
    constructor
    · rw [hdiff]
      exact Finset.sum_nonneg fun i _ => hterm i
    · constructor
      · intro h0 i
        rw [hdiff] at h0
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j)).mp h0 i (Finset.mem_univ i)
        have hneg : Real.log (P i / Q i) = -Real.log (Q i / P i) := by
          rw [Real.log_div (ne_of_gt (hP i)) (ne_of_gt (hQ i)),
              Real.log_div (ne_of_gt (hQ i)) (ne_of_gt (hP i))]
          ring
        have hlog_eq : Real.log (Q i / P i) = Q i / P i - 1 := by
          have hPi : P i ≠ 0 := ne_of_gt (hP i)
          have h1 : P i * (-Real.log (Q i / P i)) = P i * (1 - Q i / P i) := by
            rw [← hneg]
            have hsimp : P i * (1 - Q i / P i) = P i - Q i := by field_simp [hPi]
            linarith
          have h2 := mul_left_cancel₀ hPi h1
          linarith
        have hrat := (log_le_sub_one_eq_iff (div_pos (hQ i) (hP i))).2.mp hlog_eq
        have hQP : Q i = P i := (div_eq_one_iff_eq (ne_of_gt (hP i))).mp hrat
        exact hQP.symm
      · intro heq
        unfold klDivergence
        apply Finset.sum_eq_zero
        intro i _
        rw [heq i, div_self (ne_of_gt (hQ i)), Real.log_one, mul_zero]

/-! ### Target 3: Eq. (6) Erratum Proof & Exact Variance-Pooling Tradeoff -/

private lemma hasDerivAt_quad_term (r sB sSEM : ℝ) (hv : sB ^ 2 + sSEM ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => r ^ 2 / (2 * (s ^ 2 + sSEM ^ 2)))
      (-(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2) sB := by
  have hv_d : HasDerivAt (fun s : ℝ => s ^ 2 + sSEM ^ 2) (2 * sB) sB := by
    have h := (hasDerivAt_pow 2 sB).add_const (sSEM ^ 2)
    simpa using h
  have hden : HasDerivAt (fun s : ℝ => 2 * (s ^ 2 + sSEM ^ 2)) (2 * (2 * sB)) sB :=
    hv_d.const_mul 2
  have hdiv := (hasDerivAt_const sB (r ^ 2)).div hden (mul_ne_zero two_ne_zero hv)
  have hd : (0 * (2 * (sB ^ 2 + sSEM ^ 2)) - r ^ 2 * (2 * (2 * sB))) /
      (2 * (sB ^ 2 + sSEM ^ 2)) ^ 2 = -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 := by
    field_simp [hv]
    ring
  rw [← hd]
  exact hdiv

private lemma hasDerivAt_log_pooled (sB sSEM : ℝ) (hv : sB ^ 2 + sSEM ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + sSEM ^ 2))
      (2 * sB / (sB ^ 2 + sSEM ^ 2)) sB := by
  have hv_d : HasDerivAt (fun s : ℝ => s ^ 2 + sSEM ^ 2) (2 * sB) sB := by
    have h := (hasDerivAt_pow 2 sB).add_const (sSEM ^ 2)
    simpa using h
  exact hv_d.log hv

private lemma printedErrorEnergy_eq (r s sSEM : ℝ) (hs : 0 < s) (hSEM : 0 < sSEM) :
    printedErrorEnergy r s sSEM =
      r ^ 2 / (2 * (s ^ 2 + sSEM ^ 2)) + (1 / 2) * Real.log (1 + sSEM ^ 2 / s ^ 2) := by
  unfold printedErrorEnergy
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hv : 0 < s ^ 2 + sSEM ^ 2 := by positivity
  have hlog_sq : Real.log (s ^ 2) = 2 * Real.log s := by
    rw [Real.log_pow]
    norm_num
  have hratio : (s ^ 2 + sSEM ^ 2) / s ^ 2 = 1 + sSEM ^ 2 / s ^ 2 := by
    field_simp [ne_of_gt hs2]
  rw [← hratio, Real.log_div (ne_of_gt hv) (ne_of_gt hs2), hlog_sq]
  ring

theorem solution_variance_pooling_and_eq6_erratum :
    TargetVariancePoolingAndEq6Erratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Printed Eq. (6) exact derivative and strict negativity for all sB > 0, sSEM > 0
    intro r sB sSEM hsB hSEM
    have hv_pos : 0 < sB ^ 2 + sSEM ^ 2 := by positivity
    have hv : sB ^ 2 + sSEM ^ 2 ≠ 0 := ne_of_gt hv_pos
    have h1 := hasDerivAt_quad_term r sB sSEM hv
    have h2 := Real.hasDerivAt_log (ne_of_gt hsB)
    have h3 := (hasDerivAt_log_pooled sB sSEM hv).const_mul (1 / 2 : ℝ)
    constructor
    · unfold printedErrorEnergy
      have hd : -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 - sB⁻¹ +
          (1 / 2) * (2 * sB / (sB ^ 2 + sSEM ^ 2)) =
          -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 - sSEM ^ 2 / (sB * (sB ^ 2 + sSEM ^ 2)) := by
        field_simp [ne_of_gt hsB, hv]
        ring
      rw [← hd]
      exact (h1.sub h2).add h3
    · have ht1 : 0 ≤ r ^ 2 * sB / (sB ^ 2 + sSEM ^ 2) ^ 2 := by positivity
      have ht2 : 0 < sSEM ^ 2 / (sB * (sB ^ 2 + sSEM ^ 2)) := by positivity
      have hneg : -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 =
          -(r ^ 2 * sB / (sB ^ 2 + sSEM ^ 2) ^ 2) := by ring
      linarith
  · -- (1b) Global strict decrease of printed Eq. (6) on (0, ∞)
    intro r sSEM s1 s2 hSEM hs1 hlt
    have hs2 : 0 < s2 := lt_trans hs1 hlt
    rw [printedErrorEnergy_eq r s2 sSEM hs2 hSEM, printedErrorEnergy_eq r s1 sSEM hs1 hSEM]
    have hsq_lt : s1 ^ 2 < s2 ^ 2 := by nlinarith
    have hden_lt : 2 * (s1 ^ 2 + sSEM ^ 2) < 2 * (s2 ^ 2 + sSEM ^ 2) := by linarith
    have hden1_pos : 0 < 2 * (s1 ^ 2 + sSEM ^ 2) := by positivity
    have hden2_pos : 0 < 2 * (s2 ^ 2 + sSEM ^ 2) := by positivity
    have hquad_le : r ^ 2 / (2 * (s2 ^ 2 + sSEM ^ 2)) ≤ r ^ 2 / (2 * (s1 ^ 2 + sSEM ^ 2)) := by
      have hinv : 1 / (2 * (s2 ^ 2 + sSEM ^ 2)) ≤ 1 / (2 * (s1 ^ 2 + sSEM ^ 2)) :=
        one_div_le_one_div_of_le hden1_pos (le_of_lt hden_lt)
      calc r ^ 2 / (2 * (s2 ^ 2 + sSEM ^ 2))
          = r ^ 2 * (1 / (2 * (s2 ^ 2 + sSEM ^ 2))) := by ring
        _ ≤ r ^ 2 * (1 / (2 * (s1 ^ 2 + sSEM ^ 2))) :=
            mul_le_mul_of_nonneg_left hinv (sq_nonneg r)
        _ = r ^ 2 / (2 * (s1 ^ 2 + sSEM ^ 2)) := by ring
    have harg_lt : 1 + sSEM ^ 2 / s2 ^ 2 < 1 + sSEM ^ 2 / s1 ^ 2 := by
      have hdiv_lt : sSEM ^ 2 / s2 ^ 2 < sSEM ^ 2 / s1 ^ 2 :=
        div_lt_div_of_pos_left (sq_pos_of_pos hSEM) (sq_pos_of_pos hs1) hsq_lt
      linarith
    have hlog_lt : Real.log (1 + sSEM ^ 2 / s2 ^ 2) < Real.log (1 + sSEM ^ 2 / s1 ^ 2) :=
      Real.log_lt_log (by positivity) harg_lt
    linarith
  · -- (1c) Concrete counterexample inside the paper's Gibbs sampling box [0.0001, 10]
    constructor
    · rw [printedErrorEnergy_eq 2 10 1 (by norm_num) (by norm_num)]
      have hlog : Real.log (1 + (1 : ℝ) ^ 2 / 10 ^ 2) ≤ (1 + (1 : ℝ) ^ 2 / 10 ^ 2) - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    · rw [printedErrorEnergy_eq 2 1 1 (by norm_num) (by norm_num)]
      have harg : (1 : ℝ) + (1 : ℝ) ^ 2 / 1 ^ 2 = 2 := by norm_num
      rw [harg]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
  · -- (2a) Sign-corrected Eq. (6) (+log σ_B) exact derivative and high-noise restoring penalty
    intro r sB sSEM hsB hSEM
    have hv_pos : 0 < sB ^ 2 + sSEM ^ 2 := by positivity
    have hv : sB ^ 2 + sSEM ^ 2 ≠ 0 := ne_of_gt hv_pos
    have h1 := hasDerivAt_quad_term r sB sSEM hv
    have h2 := Real.hasDerivAt_log (ne_of_gt hsB)
    have h3 := (hasDerivAt_log_pooled sB sSEM hv).const_mul (1 / 2 : ℝ)
    constructor
    · unfold scaleJeffreysErrorEnergy
      have hd : -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 + sB⁻¹ +
          (1 / 2) * (2 * sB / (sB ^ 2 + sSEM ^ 2)) =
          (2 * sB ^ 4 + (3 * sSEM ^ 2 - r ^ 2) * sB ^ 2 + sSEM ^ 4) /
            (sB * (sB ^ 2 + sSEM ^ 2) ^ 2) := by
        field_simp [ne_of_gt hsB, hv]
        ring
      rw [← hd]
      exact (h1.add h2).add h3
    · intro hbig
      have hnum : 0 < 2 * sB ^ 4 + (3 * sSEM ^ 2 - r ^ 2) * sB ^ 2 + sSEM ^ 4 := by
        have hrew : 2 * sB ^ 4 + (3 * sSEM ^ 2 - r ^ 2) * sB ^ 2 + sSEM ^ 4 =
            (2 * sB ^ 2 - r ^ 2) * sB ^ 2 + 3 * sSEM ^ 2 * sB ^ 2 + sSEM ^ 4 := by ring
        rw [hrew]
        have ht1 : 0 ≤ (2 * sB ^ 2 - r ^ 2) * sB ^ 2 :=
          mul_nonneg (by linarith) (sq_nonneg sB)
        have ht2 : 0 < 3 * sSEM ^ 2 * sB ^ 2 := by positivity
        have ht3 : 0 < sSEM ^ 4 := by positivity
        linarith
      exact div_pos hnum (by positivity)
  · -- (2b) Sign-corrected Eq. (6) unique global minimum at sSEM = 0
    intro r sB hr hsB
    set s0 := |r| / Real.sqrt 2
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs0_pos : 0 < s0 := div_pos (abs_pos.mpr hr) hsqrt2
    have hs0_sq : s0 ^ 2 = r ^ 2 / 2 := by
      dsimp only [s0]
      rw [div_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    have hform : ∀ s : ℝ, 0 < s →
        scaleJeffreysErrorEnergy r s 0 = r ^ 2 / (2 * s ^ 2) + Real.log (s ^ 2) := by
      intro s hs
      unfold scaleJeffreysErrorEnergy
      have hlog_sq : Real.log (s ^ 2) = 2 * Real.log s := by
        rw [Real.log_pow]; norm_num
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      linarith
    have hdiff :
        scaleJeffreysErrorEnergy r sB 0 - scaleJeffreysErrorEnergy r s0 0 =
          (s0 ^ 2 / sB ^ 2 - 1) - Real.log (s0 ^ 2 / sB ^ 2) := by
      rw [hform sB hsB, hform s0 hs0_pos]
      rw [Real.log_div (ne_of_gt (sq_pos_of_pos hs0_pos)) (ne_of_gt (sq_pos_of_pos hsB))]
      have h1 : r ^ 2 / (2 * sB ^ 2) = s0 ^ 2 / sB ^ 2 := by
        rw [hs0_sq]; ring
      have h2 : r ^ 2 / (2 * s0 ^ 2) = 1 := by
        rw [hs0_sq]
        field_simp [pow_ne_zero 2 hr]
      linarith
    have hrat_pos : 0 < s0 ^ 2 / sB ^ 2 := div_pos (sq_pos_of_pos hs0_pos) (sq_pos_of_pos hsB)
    have ⟨hle, heq_iff⟩ := log_le_sub_one_eq_iff hrat_pos
    constructor
    · linarith
    · constructor
      · intro heq
        have hlog1 : Real.log (s0 ^ 2 / sB ^ 2) = s0 ^ 2 / sB ^ 2 - 1 := by linarith
        have hrat1 : s0 ^ 2 / sB ^ 2 = 1 := heq_iff.mp hlog1
        have hsq_eq : sB ^ 2 = s0 ^ 2 :=
          ((div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hsB))).mp hrat1).symm
        nlinarith [hsB, hs0_pos]
      · intro heq; rw [heq]
  · -- (3) Exact two-regime variance-pooling tradeoff for pooledErrorEnergy
    intro c r sSEM hc hSEM
    refine ⟨?_, ?_, ?_⟩
    · intro sB
      have hv_pos : 0 < sB ^ 2 + sSEM ^ 2 := by positivity
      have hv : sB ^ 2 + sSEM ^ 2 ≠ 0 := ne_of_gt hv_pos
      have h1 := hasDerivAt_quad_term r sB sSEM hv
      have h2 := (hasDerivAt_log_pooled sB sSEM hv).const_mul c
      unfold pooledErrorEnergy
      have hd : -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 +
          c * (2 * sB / (sB ^ 2 + sSEM ^ 2)) =
          sB * (2 * c * (sB ^ 2 + sSEM ^ 2) - r ^ 2) / (sB ^ 2 + sSEM ^ 2) ^ 2 := by
        field_simp [hv]
        ring
      rw [← hd]
      exact h1.add h2
    · intro hdom
      dsimp only
      set sStar := Real.sqrt (r ^ 2 / (2 * c) - sSEM ^ 2)
      have hsub_pos : 0 < r ^ 2 / (2 * c) - sSEM ^ 2 := by
        have hlt : sSEM ^ 2 < r ^ 2 / (2 * c) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
        linarith
      have hsStar_pos : 0 < sStar := Real.sqrt_pos.mpr hsub_pos
      have hsStar_sq : sStar ^ 2 = r ^ 2 / (2 * c) - sSEM ^ 2 := Real.sq_sqrt (le_of_lt hsub_pos)
      have hpool : sStar ^ 2 + sSEM ^ 2 = r ^ 2 / (2 * c) := by linarith
      refine ⟨hsStar_pos, hpool, ?_⟩
      intro sB
      set vStar := sStar ^ 2 + sSEM ^ 2
      set v := sB ^ 2 + sSEM ^ 2
      have hvStar_pos : 0 < vStar := by positivity
      have hv_pos : 0 < v := by positivity
      have hrat_pos : 0 < vStar / v := div_pos hvStar_pos hv_pos
      have hr2 : r ^ 2 = 2 * c * vStar := by
        have h : vStar = r ^ 2 / (2 * c) := hpool
        have hc2 : (2 * c) ≠ 0 := by positivity
        field_simp [hc2] at h
        linarith
      have hdiff :
          pooledErrorEnergy c r sB sSEM - pooledErrorEnergy c r sStar sSEM =
            c * ((vStar / v - 1) - Real.log (vStar / v)) := by
        unfold pooledErrorEnergy
        change r ^ 2 / (2 * v) + c * Real.log v - (r ^ 2 / (2 * vStar) + c * Real.log vStar) = _
        rw [Real.log_div (ne_of_gt hvStar_pos) (ne_of_gt hv_pos), hr2]
        field_simp [ne_of_gt hv_pos, ne_of_gt hvStar_pos]
        ring
      have ⟨hle, heq_iff⟩ := log_le_sub_one_eq_iff hrat_pos
      constructor
      · have : 0 ≤ c * ((vStar / v - 1) - Real.log (vStar / v)) :=
          mul_nonneg (le_of_lt hc) (by linarith)
        linarith
      · constructor
        · intro heq
          have h0 : c * ((vStar / v - 1) - Real.log (vStar / v)) = 0 := by linarith
          have hlog1 : Real.log (vStar / v) = vStar / v - 1 := by
            have := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc)
            linarith
          have hrat1 : vStar / v = 1 := heq_iff.mp hlog1
          have hv_eq : vStar = v := (div_eq_one_iff_eq (ne_of_gt hv_pos)).mp hrat1
          linarith
        · intro hsq
          unfold pooledErrorEnergy
          rw [hsq]
    · intro hsat sB
      set v0 := sSEM ^ 2
      set v := sB ^ 2 + sSEM ^ 2
      have hv0_pos : 0 < v0 := sq_pos_of_pos hSEM
      have hv_pos : 0 < v := by positivity
      have hrat_pos : 0 < v0 / v := div_pos hv0_pos hv_pos
      have hdiff :
          pooledErrorEnergy c r sB sSEM - pooledErrorEnergy c r 0 sSEM =
            c * ((v0 / v - 1) - Real.log (v0 / v)) +
              (2 * c * v0 - r ^ 2) * sB ^ 2 / (2 * v0 * v) := by
        unfold pooledErrorEnergy
        have h0eq : (0 : ℝ) ^ 2 + sSEM ^ 2 = v0 := by dsimp only [v0]; ring
        rw [h0eq]
        change r ^ 2 / (2 * v) + c * Real.log v - (r ^ 2 / (2 * v0) + c * Real.log v0) = _
        rw [Real.log_div (ne_of_gt hv0_pos) (ne_of_gt hv_pos)]
        have hv_sub : v = sB ^ 2 + v0 := rfl
        field_simp [ne_of_gt hv_pos, ne_of_gt hv0_pos]
        rw [hv_sub]
        ring
      have ⟨hle, heq_iff⟩ := log_le_sub_one_eq_iff hrat_pos
      have ht1 : 0 ≤ c * ((v0 / v - 1) - Real.log (v0 / v)) :=
        mul_nonneg (le_of_lt hc) (by linarith)
      have ht2 : 0 ≤ (2 * c * v0 - r ^ 2) * sB ^ 2 / (2 * v0 * v) :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg sB)) (by positivity)
      constructor
      · linarith
      · constructor
        · intro heq
          have ht1_zero : c * ((v0 / v - 1) - Real.log (v0 / v)) = 0 := by linarith
          have hlog1 : Real.log (v0 / v) = v0 / v - 1 := by
            have := (mul_eq_zero.mp ht1_zero).resolve_left (ne_of_gt hc)
            linarith
          have hrat1 : v0 / v = 1 := heq_iff.mp hlog1
          have hv_eq : v0 = v := (div_eq_one_iff_eq (ne_of_gt hv_pos)).mp hrat1
          have hsB2 : sB ^ 2 = 0 := by linarith
          exact sq_eq_zero_iff.mp hsB2
        · intro h0
          rw [h0]

end BioProblems.Proofs.AlphaFoldMetainference
