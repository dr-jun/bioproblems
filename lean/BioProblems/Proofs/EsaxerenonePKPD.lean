import BioProblems.Statements.EsaxerenonePKPD

/-!
# Verified Proofs for Esaxerenone Phase I Non-Compartmental PK/PD

Machine-checked Lean 4 proofs for Kato M, Furuie H, Shimizu T, Miyazaki A, Kobayashi F, Ishizuka H
(2018), *British Journal of Clinical Pharmacology* 84(8):1821–1829 (`PMC6046505`):
1. Terminal half-life duality, NCA clearance–volume identities, finite-cohort Cauchy–Schwarz
   consistency envelope, and Table 1 50 mg `V_z/F` erratum refutation
   (`solution_nca_clearance_volume_and_table1_audit`).
2. Steady-state accumulation ratio `R_ac > 1`, geometric superposition, exact derivative and
   monotonicity, doubling threshold, published `1.36–1.98` regime, and Day 4 / Day 10 steady-state
   attainment (`solution_steady_state_accumulation_and_regime`).
3. Power-model dose proportionality `Y(D) = α · D^β`, exact `β = 1` equivalence to constant
   apparent clearance, sub- and super-proportional monotonicity, and Gough–Smith bioequivalence bounds
   (`solution_power_model_dose_proportionality`).
-/

namespace BioProblems.Proofs.EsaxerenonePKPD

open BioProblems.Statements.EsaxerenonePKPD

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num : (1 : ℝ) < 2)

private lemma exp_neg_nat_mul_log_two (m : ℕ) :
    Real.exp (-(m : ℝ) * Real.log 2) = (1 / 2 : ℝ) ^ m := by
  rw [show -(m : ℝ) * Real.log 2 = (m : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private lemma exp_lt_of_pow_lt {x r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (h : Real.exp ((k : ℝ) * x) < r ^ k) : Real.exp x < r := by
  by_contra hle
  have hle' : r ≤ Real.exp x := not_lt.mp hle
  have hpow : r ^ k ≤ Real.exp x ^ k := pow_le_pow_left₀ hr hle' k
  rw [← Real.exp_nat_mul] at hpow
  linarith

private lemma lt_exp_of_pow_lt {x r : ℝ} {k : ℕ} (h : r ^ k < Real.exp ((k : ℝ) * x)) :
    r < Real.exp x := by
  by_contra hle
  have hle' : Real.exp x ≤ r := not_lt.mp hle
  have hpow : Real.exp x ^ k ≤ r ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hle' k
  rw [← Real.exp_nat_mul] at hpow
  linarith

private lemma cohort_cauchy_schwarz {n : ℕ} (hn : 0 < n) (cl tHalf : Fin n → ℝ) (sCl sT : ℝ)
    (hsCl : 0 ≤ sCl) (hsT : 0 ≤ sT)
    (hvarCl : cohortVarPop cl ≤ sCl ^ 2) (hvarT : cohortVarPop tHalf ≤ sT ^ 2) :
    |cohortMean (fun i => cl i * tHalf i / Real.log 2) -
      cohortMean cl * cohortMean tHalf / Real.log 2| ≤ sCl * sT / Real.log 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hsum_cl : (∑ i : Fin n, cl i) = (n : ℝ) * cohortMean cl := by
    unfold cohortMean
    field_simp [hn_ne]
  have hsum_t : (∑ i : Fin n, tHalf i) = (n : ℝ) * cohortMean tHalf := by
    unfold cohortMean
    field_simp [hn_ne]
  have hcov :
      (∑ i : Fin n, (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf)) =
        (∑ i : Fin n, cl i * tHalf i) - (n : ℝ) * cohortMean cl * cohortMean tHalf := by
    have hexp : ∀ i : Fin n,
        (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf) =
          cl i * tHalf i - cohortMean cl * tHalf i - cl i * cohortMean tHalf +
            cohortMean cl * cohortMean tHalf := fun i => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_cl, hsum_t]
    ring
  have hlhs :
      cohortMean (fun i => cl i * tHalf i / Real.log 2) -
        cohortMean cl * cohortMean tHalf / Real.log 2 =
        (∑ i : Fin n, (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf)) /
          ((n : ℝ) * Real.log 2) := by
    rw [hcov]
    unfold cohortMean
    rw [← Finset.sum_div]
    field_simp [hn_ne, hlog2_ne]
  have hsq_cl : (∑ i : Fin n, (cl i - cohortMean cl) ^ 2) ≤ sCl ^ 2 * (n : ℝ) := by
    unfold cohortVarPop at hvarCl
    exact (div_le_iff₀ hn_pos).mp hvarCl
  have hsq_t : (∑ i : Fin n, (tHalf i - cohortMean tHalf) ^ 2) ≤ sT ^ 2 * (n : ℝ) := by
    unfold cohortVarPop at hvarT
    exact (div_le_iff₀ hn_pos).mp hvarT
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => cl i - cohortMean cl)
    (fun i : Fin n => tHalf i - cohortMean tHalf)
  have hprod_le :
      (∑ i : Fin n, (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf)) ^ 2 ≤
        ((n : ℝ) * sCl * sT) ^ 2 := by
    calc (∑ i : Fin n, (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf)) ^ 2
        ≤ (∑ i : Fin n, (cl i - cohortMean cl) ^ 2) *
            (∑ i : Fin n, (tHalf i - cohortMean tHalf) ^ 2) := hcs
      _ ≤ (sCl ^ 2 * (n : ℝ)) * (sT ^ 2 * (n : ℝ)) :=
            mul_le_mul hsq_cl hsq_t (Finset.sum_nonneg (fun i _ => sq_nonneg _))
              (mul_nonneg (sq_nonneg _) (le_of_lt hn_pos))
      _ = ((n : ℝ) * sCl * sT) ^ 2 := by ring
  have hbound_nonneg : 0 ≤ (n : ℝ) * sCl * sT :=
    mul_nonneg (mul_nonneg (le_of_lt hn_pos) hsCl) hsT
  have habs_cov :
      |∑ i : Fin n, (cl i - cohortMean cl) * (tHalf i - cohortMean tHalf)| ≤
        (n : ℝ) * sCl * sT := by
    have hsq := sq_le_sq.mp hprod_le
    rwa [abs_of_nonneg hbound_nonneg] at hsq
  rw [hlhs, abs_div, abs_of_pos (mul_pos hn_pos hlog2)]
  rw [div_le_div_iff₀ (mul_pos hn_pos hlog2) hlog2]
  nlinarith

theorem solution_nca_clearance_volume_and_table1_audit :
    TargetNCAClearanceVolumeAndTable1Audit := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam hlam
    refine ⟨div_pos hlog2 hlam, ?_, ?_⟩
    · unfold elimRate halfLife
      field_simp [hlog2_ne, ne_of_gt hlam]
    · unfold halfLife
      have hd : HasDerivAt (fun x : ℝ => Real.log 2 / x)
          ((0 * lam - Real.log 2 * 1) / lam ^ 2) lam :=
        (hasDerivAt_const lam (Real.log 2)).div (hasDerivAt_id lam) (ne_of_gt hlam)
      convert hd using 1
      ring
  · intro tHalf ht
    refine ⟨div_pos hlog2 ht, ?_⟩
    unfold halfLife elimRate
    field_simp [hlog2_ne, ne_of_gt ht]
  · intro lam1 lam2 h1 h12
    unfold halfLife
    exact div_lt_div_of_pos_left hlog2 h1 h12
  · intro D auc lam hD hauc hlam
    refine ⟨div_pos hD hauc, div_pos (div_pos hD hauc) hlam, ?_, ?_, ?_⟩
    · unfold apparentVolume halfLife
      field_simp [hlog2_ne, ne_of_gt hlam]
    · unfold apparentVolume apparentClearance
      field_simp [ne_of_gt hlam, ne_of_gt hauc]
    · intro k hk
      unfold apparentVolume apparentClearance
      constructor
      · field_simp [ne_of_gt hk, ne_of_gt hauc]
      · field_simp [ne_of_gt hk, ne_of_gt hauc, ne_of_gt hlam]
  · intro n hn cl tHalf sCl sT hsCl hsT hvarCl hvarT
    exact cohort_cauchy_schwarz hn cl tHalf sCl sT hsCl hsT hvarCl hvarT
  · intro cl tHalf hmeanCl hvarCl hmeanT hvarT
    have hcs := cohort_cauchy_schwarz (by norm_num : (0 : ℕ) < 8) cl tHalf
      (585 / 1000) (255 / 100) (by norm_num) (by norm_num) hvarCl hvarT
    have hcl_lo : (4805 / 1000 : ℝ) ≤ cohortMean cl := by
      have := (abs_le.mp hmeanCl).1
      linarith
    have hcl_hi : cohortMean cl ≤ (4815 / 1000 : ℝ) := by
      have := (abs_le.mp hmeanCl).2
      linarith
    have ht_lo : (2235 / 100 : ℝ) ≤ cohortMean tHalf := by
      have := (abs_le.mp hmeanT).1
      linarith
    have ht_hi : cohortMean tHalf ≤ (2245 / 100 : ℝ) := by
      have := (abs_le.mp hmeanT).2
      linarith
    have hprod_lo : (4805 / 1000 : ℝ) * (2235 / 100) ≤ cohortMean cl * cohortMean tHalf :=
      mul_le_mul hcl_lo ht_lo (by norm_num) (by linarith)
    have hprod_hi : cohortMean cl * cohortMean tHalf ≤ (4815 / 1000 : ℝ) * (2245 / 100) :=
      mul_le_mul hcl_hi ht_hi (by linarith) (by norm_num)
    have hlog2_gt : (6931 / 10000 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlog2_lt : Real.log 2 < (6932 / 10000 : ℝ) := by
      have := Real.log_two_lt_d9
      linarith
    have hlo_cs :
        (cohortMean cl * cohortMean tHalf - (585 / 1000) * (255 / 100)) / Real.log 2 ≤
          cohortMean (fun i => cl i * tHalf i / Real.log 2) := by
      have := (abs_le.mp hcs).1
      linarith [sub_div (cohortMean cl * cohortMean tHalf) ((585 / 1000 : ℝ) * (255 / 100)) (Real.log 2)]
    have hhi_cs :
        cohortMean (fun i => cl i * tHalf i / Real.log 2) ≤
          (cohortMean cl * cohortMean tHalf + (585 / 1000) * (255 / 100)) / Real.log 2 := by
      have := (abs_le.mp hcs).2
      linarith [add_div (cohortMean cl * cohortMean tHalf) ((585 / 1000 : ℝ) * (255 / 100)) (Real.log 2)]
    have h152 : (152 : ℝ) < cohortMean (fun i => cl i * tHalf i / Real.log 2) := by
      have hnum : (152 : ℝ) * Real.log 2 <
          cohortMean cl * cohortMean tHalf - (585 / 1000) * (255 / 100) := by
        nlinarith
      have hdiv : (152 : ℝ) <
          (cohortMean cl * cohortMean tHalf - (585 / 1000) * (255 / 100)) / Real.log 2 :=
        (lt_div_iff₀ hlog2).mpr hnum
      linarith
    have h159 : cohortMean (fun i => cl i * tHalf i / Real.log 2) < (159 : ℝ) := by
      have hnum : cohortMean cl * cohortMean tHalf + (585 / 1000) * (255 / 100) <
          (159 : ℝ) * Real.log 2 := by
        nlinarith
      have hdiv :
          (cohortMean cl * cohortMean tHalf + (585 / 1000) * (255 / 100)) / Real.log 2 < 159 :=
        (div_lt_iff₀ hlog2).mpr hnum
      linarith
    exact ⟨h152, h159, by linarith⟩

theorem solution_steady_state_accumulation_and_regime :
    TargetSteadyStateAccumulationAndRegime := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have hden_pos : ∀ lam tau : ℝ, 0 < lam → 0 < tau → 0 < 1 - Real.exp (-lam * tau) := by
    intro lam tau hlam htau
    have hlt : Real.exp (-lam * tau) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam tau hlam htau
    have hd : 0 < 1 - Real.exp (-lam * tau) := hden_pos lam tau hlam htau
    have hd_ne : 1 - Real.exp (-lam * tau) ≠ 0 := ne_of_gt hd
    have hexp_pos : 0 < Real.exp (-lam * tau) := Real.exp_pos _
    refine ⟨?_, ?_, ?_⟩
    · unfold accumRatio
      rw [one_lt_div hd]
      linarith
    · unfold accumRatio
      have h1 : (1 : ℝ) = (1 - Real.exp (-lam * tau)) + Real.exp (-lam * tau) := by ring
      calc 1 / (1 - Real.exp (-lam * tau))
          = ((1 - Real.exp (-lam * tau)) + Real.exp (-lam * tau)) /
              (1 - Real.exp (-lam * tau)) := by rw [← h1]
        _ = 1 + Real.exp (-lam * tau) * (1 / (1 - Real.exp (-lam * tau))) := by
              rw [add_div, div_self hd_ne]
              ring
    · intro N
      induction N with
      | zero =>
        unfold steadyStateFraction
        simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        unfold steadyStateFraction accumRatio
        have hexp_succ :
            Real.exp (-lam * ((m + 1 : ℕ) : ℝ) * tau) =
              Real.exp (-lam * (m : ℝ) * tau) * Real.exp (-lam * tau) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [hexp_succ]
        have hadd : Real.exp (-lam * (m : ℝ) * tau) =
            (Real.exp (-lam * (m : ℝ) * tau) * (1 - Real.exp (-lam * tau))) *
              (1 / (1 - Real.exp (-lam * tau))) := by
          rw [mul_one_div, mul_div_cancel_right₀ _ hd_ne]
        calc (1 - Real.exp (-lam * (m : ℝ) * tau)) * (1 / (1 - Real.exp (-lam * tau))) +
              Real.exp (-lam * (m : ℝ) * tau)
            = (1 - Real.exp (-lam * (m : ℝ) * tau)) * (1 / (1 - Real.exp (-lam * tau))) +
              (Real.exp (-lam * (m : ℝ) * tau) * (1 - Real.exp (-lam * tau))) *
                (1 / (1 - Real.exp (-lam * tau))) := by rw [← hadd]
          _ = (1 - Real.exp (-lam * (m : ℝ) * tau) * Real.exp (-lam * tau)) *
                (1 / (1 - Real.exp (-lam * tau))) := by ring
  · intro lam tau hlam htau
    have hd_ne : 1 - Real.exp (-lam * tau) ≠ 0 := ne_of_gt (hden_pos lam tau hlam htau)
    unfold accumRatio
    have hlin : HasDerivAt (fun l : ℝ => -l * tau) (-tau) lam := by
      have h := (hasDerivAt_id lam).neg.mul_const tau
      simpa using h
    have hexp : HasDerivAt (fun l : ℝ => Real.exp (-l * tau))
        (Real.exp (-lam * tau) * (-tau)) lam := hlin.exp
    have hsub : HasDerivAt (fun l : ℝ => 1 - Real.exp (-l * tau))
        (0 - Real.exp (-lam * tau) * (-tau)) lam :=
      (hasDerivAt_const lam (1 : ℝ)).sub hexp
    have hdiv : HasDerivAt (fun l : ℝ => 1 / (1 - Real.exp (-l * tau)))
        ((0 * (1 - Real.exp (-lam * tau)) - 1 * (0 - Real.exp (-lam * tau) * (-tau))) /
          (1 - Real.exp (-lam * tau)) ^ 2) lam :=
      (hasDerivAt_const lam (1 : ℝ)).div hsub hd_ne
    convert hdiv using 1
    ring
  · intro lam1 lam2 tau hlam1 h12 htau
    unfold accumRatio
    have hd1 : 0 < 1 - Real.exp (-lam1 * tau) := hden_pos lam1 tau hlam1 htau
    have hexp_lt : Real.exp (-lam2 * tau) < Real.exp (-lam1 * tau) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact one_div_lt_one_div_of_lt hd1 (by linarith)
  · intro lam tau1 tau2 hlam htau1 h12
    unfold accumRatio
    have hd1 : 0 < 1 - Real.exp (-lam * tau1) := hden_pos lam tau1 hlam htau1
    have hexp_lt : Real.exp (-lam * tau2) < Real.exp (-lam * tau1) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact one_div_lt_one_div_of_lt hd1 (by linarith)
  · intro t1 t2 tau ht1 h12 htau
    unfold accumRatio elimRate
    have hlam2 : 0 < Real.log 2 / t2 := div_pos hlog2 (lt_trans ht1 h12)
    have hd2 : 0 < 1 - Real.exp (-(Real.log 2 / t2) * tau) := hden_pos _ tau hlam2 htau
    have hdiv_lt : Real.log 2 / t2 < Real.log 2 / t1 := div_lt_div_of_pos_left hlog2 ht1 h12
    have hexp_lt : Real.exp (-(Real.log 2 / t1) * tau) < Real.exp (-(Real.log 2 / t2) * tau) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact one_div_lt_one_div_of_lt hd2 (by linarith)
  · intro tHalf tau ht htau
    have hlam : 0 < elimRate tHalf := div_pos hlog2 ht
    have hd : 0 < 1 - Real.exp (-elimRate tHalf * tau) := hden_pos _ tau hlam htau
    have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    constructor
    · unfold accumRatio
      rw [div_eq_iff (ne_of_gt hd)]
      constructor
      · intro h
        have hexp : Real.exp (-elimRate tHalf * tau) = Real.exp (-Real.log 2) := by
          rw [hhalf]; linarith
        have heq : -elimRate tHalf * tau = -Real.log 2 := Real.exp_injective hexp
        unfold elimRate at heq
        have hmul : Real.log 2 * tau = Real.log 2 * tHalf := by
          have h1 : Real.log 2 / tHalf * tau = Real.log 2 := by linarith
          have h2 : (Real.log 2 * tau) / tHalf = Real.log 2 := by
            simpa [div_mul_eq_mul_div] using h1
          exact (div_eq_iff (ne_of_gt ht)).mp h2
        exact (mul_left_cancel₀ (ne_of_gt hlog2) hmul).symm
      · intro heq
        rw [heq]
        unfold elimRate
        have hcancel : -(Real.log 2 / tau) * tau = -Real.log 2 := by
          field_simp [ne_of_gt htau]
        rw [hcancel, hhalf]
        ring
    · unfold accumRatio
      rw [div_lt_iff₀ hd]
      constructor
      · intro h
        have hexp : Real.exp (-elimRate tHalf * tau) < Real.exp (-Real.log 2) := by
          rw [hhalf]; linarith
        have hlt : -elimRate tHalf * tau < -Real.log 2 := Real.exp_lt_exp.mp hexp
        unfold elimRate at hlt
        have h1 : Real.log 2 < Real.log 2 / tHalf * tau := by linarith
        have h2 : Real.log 2 * tHalf < Real.log 2 * tau := by
          have := (lt_div_iff₀ ht).mp (by
            have : Real.log 2 < (Real.log 2 * tau) / tHalf := by
              simpa [div_mul_eq_mul_div] using h1
            exact this)
          linarith
        nlinarith
      · intro hlt
        have h1 : -elimRate tHalf * tau < -Real.log 2 := by
          unfold elimRate
          have hmul : Real.log 2 * tHalf < Real.log 2 * tau := mul_lt_mul_of_pos_left hlt hlog2
          have hdiv : Real.log 2 < (Real.log 2 * tau) / tHalf := (lt_div_iff₀ ht).mpr hmul
          have : Real.log 2 < Real.log 2 / tHalf * tau := by
            simpa [div_mul_eq_mul_div] using hdiv
          linarith
        have hexp : Real.exp (-elimRate tHalf * tau) < 1 / 2 := by
          rw [← hhalf]
          exact Real.exp_lt_exp.mpr h1
        linarith
  · intro tHalf ht_lo ht_hi
    have ht_pos : 0 < tHalf := by linarith
    have hd : 0 < 1 - Real.exp (-elimRate tHalf * 24) :=
      hden_pos (elimRate tHalf) 24 (div_pos hlog2 ht_pos) (by norm_num)
    constructor
    · -- Lower bound: tHalf ≥ 18.7 ⇒ 24 / tHalf < 3 / 2 ⇒ exp(-λ·24) > 1/3 ⇒ R_ac > 3/2 > 1.36
      have harg : -(3 / 2 : ℝ) * Real.log 2 < -elimRate tHalf * 24 := by
        unfold elimRate
        have h1 : (24 : ℝ) / tHalf < 3 / 2 := (div_lt_iff₀ ht_pos).mpr (by linarith)
        have h2 : (24 : ℝ) / tHalf * Real.log 2 < (3 / 2 : ℝ) * Real.log 2 :=
          mul_lt_mul_of_pos_right h1 hlog2
        have hrew : Real.log 2 / tHalf * 24 = (24 : ℝ) / tHalf * Real.log 2 := by ring
        linarith
      have hexp_13 : (1 / 3 : ℝ) < Real.exp (-(3 / 2 : ℝ) * Real.log 2) := by
        apply lt_exp_of_pow_lt (k := 2)
        have hmul : ((2 : ℕ) : ℝ) * (-(3 / 2 : ℝ) * Real.log 2) = -((3 : ℕ) : ℝ) * Real.log 2 := by
          push_cast; ring
        rw [hmul, exp_neg_nat_mul_log_two 3]
        norm_num
      have hexp_gt : (1 / 3 : ℝ) < Real.exp (-elimRate tHalf * 24) :=
        lt_trans hexp_13 (Real.exp_lt_exp.mpr harg)
      unfold accumRatio
      rw [lt_div_iff₀ hd]
      linarith
    · -- Upper bound: tHalf ≤ 22.9 ⇒ 24 / tHalf ≥ 25 / 24 ⇒ exp(-λ·24) < 49/99 ⇒ R_ac < 99/50 = 1.98
      have harg : -elimRate tHalf * 24 ≤ -(25 / 24 : ℝ) * Real.log 2 := by
        unfold elimRate
        have h1 : (25 / 24 : ℝ) ≤ 24 / tHalf := (le_div_iff₀ ht_pos).mpr (by linarith)
        have h2 : (25 / 24 : ℝ) * Real.log 2 ≤ (24 / tHalf) * Real.log 2 :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2)
        have hrew : Real.log 2 / tHalf * 24 = (24 / tHalf) * Real.log 2 := by ring
        linarith
      have hexp_49 : Real.exp (-(25 / 24 : ℝ) * Real.log 2) < (49 / 99 : ℝ) := by
        apply exp_lt_of_pow_lt (k := 24) (by norm_num)
        have hmul : ((24 : ℕ) : ℝ) * (-(25 / 24 : ℝ) * Real.log 2) =
            -((25 : ℕ) : ℝ) * Real.log 2 := by
          push_cast; ring
        rw [hmul, exp_neg_nat_mul_log_two 25]
        norm_num
      have hexp_lt : Real.exp (-elimRate tHalf * 24) < (49 / 99 : ℝ) :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr harg) hexp_49
      unfold accumRatio
      rw [div_lt_iff₀ hd]
      linarith
  · intro tHalf ht_lo ht_hi
    have ht_pos : 0 < tHalf := by linarith
    constructor
    · -- Day 4 (4 intervals = 96 h): 96 / tHalf ≥ 96 / 25.1 > 7 / 2 ⇒ exp < 1/10 ⇒ f_ss > 9/10
      unfold steadyStateFraction elimRate
      have harg : -(Real.log 2 / tHalf) * ((4 : ℕ) : ℝ) * 24 ≤ -(7 / 2 : ℝ) * Real.log 2 := by
        push_cast
        have h1 : (7 / 2 : ℝ) ≤ 96 / tHalf := (le_div_iff₀ ht_pos).mpr (by linarith)
        have h2 : (7 / 2 : ℝ) * Real.log 2 ≤ (96 / tHalf) * Real.log 2 :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2)
        have hrew : Real.log 2 / tHalf * 4 * 24 = (96 / tHalf) * Real.log 2 := by ring
        linarith
      have hexp_lt : Real.exp (-(7 / 2 : ℝ) * Real.log 2) < (1 / 10 : ℝ) := by
        apply exp_lt_of_pow_lt (k := 2) (by norm_num)
        have hmul : ((2 : ℕ) : ℝ) * (-(7 / 2 : ℝ) * Real.log 2) =
            -((7 : ℕ) : ℝ) * Real.log 2 := by
          push_cast; ring
        rw [hmul, exp_neg_nat_mul_log_two 7]
        norm_num
      have hle : Real.exp (-(Real.log 2 / tHalf) * ((4 : ℕ) : ℝ) * 24) < 1 / 10 :=
        lt_of_le_of_lt (Real.exp_le_exp.mpr harg) hexp_lt
      linarith
    · -- Day 10 (9 intervals = 216 h): 216 / tHalf ≥ 216 / 25.1 > 8 ⇒ exp ≤ 1/256 < 1/100 ⇒ f_ss > 99/100
      unfold steadyStateFraction elimRate
      have harg : -(Real.log 2 / tHalf) * ((9 : ℕ) : ℝ) * 24 ≤ -((8 : ℕ) : ℝ) * Real.log 2 := by
        push_cast
        have h1 : (8 : ℝ) ≤ 216 / tHalf := (le_div_iff₀ ht_pos).mpr (by linarith)
        have h2 : (8 : ℝ) * Real.log 2 ≤ (216 / tHalf) * Real.log 2 :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2)
        have hrew : Real.log 2 / tHalf * 9 * 24 = (216 / tHalf) * Real.log 2 := by ring
        linarith
      have hle : Real.exp (-(Real.log 2 / tHalf) * ((9 : ℕ) : ℝ) * 24) ≤ (1 / 2 : ℝ) ^ 8 := by
        rw [← exp_neg_nat_mul_log_two 8]
        exact Real.exp_le_exp.mpr harg
      linarith [show ((1 / 2 : ℝ) ^ 8) < 1 / 100 by norm_num]

private lemma powerModel_div_dose (alpha beta D : ℝ) (hD : 0 < D) :
    powerModel alpha beta D / D = alpha * D ^ (beta - 1) := by
  unfold powerModel
  rw [mul_div_assoc, Real.rpow_sub hD, Real.rpow_one]

theorem solution_power_model_dose_proportionality :
    TargetPowerModelDoseProportionality := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro alpha beta D halpha hD
    have hpow_pos : 0 < D ^ beta := Real.rpow_pos_of_pos hD beta
    refine ⟨mul_pos halpha hpow_pos, ?_, ?_, ?_⟩
    · unfold powerModel
      rw [Real.log_mul (ne_of_gt halpha) (ne_of_gt hpow_pos), Real.log_rpow hD]
    · unfold powerModel
      have hd : HasDerivAt (fun d : ℝ => d ^ beta) (beta * D ^ (beta - 1)) D :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hD))
      exact (hd.const_mul alpha).congr_deriv (by ring)
    · unfold powerModel
      have hcomb : D * D ^ (beta - 1) = D ^ beta := by
        calc D * D ^ (beta - 1)
            = D ^ (1 : ℝ) * D ^ (beta - 1) := by rw [Real.rpow_one]
          _ = D ^ (1 + (beta - 1)) := (Real.rpow_add hD 1 (beta - 1)).symm
          _ = D ^ beta := by congr 1; ring
      calc D * (beta * alpha * D ^ (beta - 1))
          = beta * alpha * (D * D ^ (beta - 1)) := by ring
        _ = beta * alpha * D ^ beta := by rw [hcomb]
        _ = beta * (alpha * D ^ beta) := by ring
  · intro alpha beta D1 D2 halpha hD1 hD2
    unfold powerModel
    rw [mul_div_mul_left _ _ (ne_of_gt halpha), Real.div_rpow (le_of_lt hD2) (le_of_lt hD1)]
  · intro alpha beta D1 D2 halpha hD1 hD2 hne
    have hnorm : powerModel alpha beta D1 / D1 = powerModel alpha beta D2 / D2 ↔ beta = 1 := by
      rw [powerModel_div_dose alpha beta D1 hD1, powerModel_div_dose alpha beta D2 hD2]
      constructor
      · intro heq
        have hrpow : D1 ^ (beta - 1) = D2 ^ (beta - 1) := mul_left_cancel₀ (ne_of_gt halpha) heq
        have hlog : Real.log (D1 ^ (beta - 1)) = Real.log (D2 ^ (beta - 1)) := congrArg Real.log hrpow
        rw [Real.log_rpow hD1, Real.log_rpow hD2] at hlog
        have hfac : (beta - 1) * (Real.log D1 - Real.log D2) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with hb | hlog_eq
        · linarith
        · exfalso
          have hlog_eq' : Real.log D1 = Real.log D2 := by linarith
          have hd_eq : D1 = D2 := by
            have := congrArg Real.exp hlog_eq'
            rwa [Real.exp_log hD1, Real.exp_log hD2] at this
          exact hne hd_eq
      · intro hb
        rw [hb]
        simp
    refine ⟨hnorm, ?_⟩
    have hcl_iff :
        apparentClearance D1 (powerModel alpha beta D1) =
          apparentClearance D2 (powerModel alpha beta D2) ↔
          powerModel alpha beta D1 / D1 = powerModel alpha beta D2 / D2 := by
      unfold apparentClearance
      have hp1 : 0 < powerModel alpha beta D1 := mul_pos halpha (Real.rpow_pos_of_pos hD1 beta)
      have hp2 : 0 < powerModel alpha beta D2 := mul_pos halpha (Real.rpow_pos_of_pos hD2 beta)
      constructor
      · intro h
        have h1 : D1 * powerModel alpha beta D2 = D2 * powerModel alpha beta D1 := by
          have := (div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hp2)).mp h
          linarith
        exact (div_eq_div_iff (ne_of_gt hD1) (ne_of_gt hD2)).mpr (by linarith)
      · intro h
        have h1 : powerModel alpha beta D1 * D2 = powerModel alpha beta D2 * D1 :=
          (div_eq_div_iff (ne_of_gt hD1) (ne_of_gt hD2)).mp h
        exact (div_eq_div_iff (ne_of_gt hp1) (ne_of_gt hp2)).mpr (by linarith)
    exact hcl_iff.trans hnorm
  · intro alpha D halpha hD
    unfold apparentClearance powerModel
    rw [Real.rpow_one]
    field_simp [ne_of_gt halpha, ne_of_gt hD]
  · intro alpha beta D1 D2 halpha hD1 h12 hbeta
    have hD2 : 0 < D2 := lt_trans hD1 h12
    have hlog_lt : Real.log D1 < Real.log D2 := Real.log_lt_log hD1 h12
    have hpow_lt : D2 ^ (beta - 1) < D1 ^ (beta - 1) := by
      have h1 : (beta - 1) * Real.log D2 < (beta - 1) * Real.log D1 := by nlinarith
      have h2 : Real.exp ((beta - 1) * Real.log D2) < Real.exp ((beta - 1) * Real.log D1) :=
        Real.exp_lt_exp.mpr h1
      simpa [Real.rpow_def_of_pos hD1, Real.rpow_def_of_pos hD2, mul_comm] using h2
    have hnorm_lt : powerModel alpha beta D2 / D2 < powerModel alpha beta D1 / D1 := by
      rw [powerModel_div_dose alpha beta D1 hD1, powerModel_div_dose alpha beta D2 hD2]
      exact mul_lt_mul_of_pos_left hpow_lt halpha
    refine ⟨hnorm_lt, ?_⟩
    unfold apparentClearance
    have hp1 : 0 < powerModel alpha beta D1 := mul_pos halpha (Real.rpow_pos_of_pos hD1 beta)
    have hp2 : 0 < powerModel alpha beta D2 := mul_pos halpha (Real.rpow_pos_of_pos hD2 beta)
    have hcross : powerModel alpha beta D2 * D1 < powerModel alpha beta D1 * D2 :=
      (div_lt_div_iff₀ hD2 hD1).mp hnorm_lt
    exact (div_lt_div_iff₀ hp1 hp2).mpr (by linarith)
  · intro alpha beta D1 D2 halpha hD1 h12 hbeta
    have hD2 : 0 < D2 := lt_trans hD1 h12
    have hlog_lt : Real.log D1 < Real.log D2 := Real.log_lt_log hD1 h12
    have hpow_lt : D1 ^ (beta - 1) < D2 ^ (beta - 1) := by
      have h1 : (beta - 1) * Real.log D1 < (beta - 1) * Real.log D2 := by nlinarith
      have h2 : Real.exp ((beta - 1) * Real.log D1) < Real.exp ((beta - 1) * Real.log D2) :=
        Real.exp_lt_exp.mpr h1
      simpa [Real.rpow_def_of_pos hD1, Real.rpow_def_of_pos hD2, mul_comm] using h2
    have hnorm_lt : powerModel alpha beta D1 / D1 < powerModel alpha beta D2 / D2 := by
      rw [powerModel_div_dose alpha beta D1 hD1, powerModel_div_dose alpha beta D2 hD2]
      exact mul_lt_mul_of_pos_left hpow_lt halpha
    refine ⟨hnorm_lt, ?_⟩
    unfold apparentClearance
    have hp1 : 0 < powerModel alpha beta D1 := mul_pos halpha (Real.rpow_pos_of_pos hD1 beta)
    have hp2 : 0 < powerModel alpha beta D2 := mul_pos halpha (Real.rpow_pos_of_pos hD2 beta)
    have hcross : powerModel alpha beta D1 * D2 < powerModel alpha beta D2 * D1 :=
      (div_lt_div_iff₀ hD1 hD2).mp hnorm_lt
    exact (div_lt_div_iff₀ hp2 hp1).mpr (by linarith)
  · intro r L U beta hr hL hU
    have hr_pos : 0 < r := by linarith
    have hlogr : 0 < Real.log r := Real.log_pos hr
    have hrpow_pos : 0 < r ^ (beta - 1) := Real.rpow_pos_of_pos hr_pos (beta - 1)
    have hL_iff : L ≤ r ^ (beta - 1) ↔ 1 + Real.log L / Real.log r ≤ beta := by
      rw [← Real.log_le_log_iff hL hrpow_pos, Real.log_rpow hr_pos,
        ← div_le_iff₀ hlogr]
      constructor <;> intro h <;> linarith
    have hU_iff : r ^ (beta - 1) ≤ U ↔ beta ≤ 1 + Real.log U / Real.log r := by
      rw [← Real.log_le_log_iff hrpow_pos hU, Real.log_rpow hr_pos,
        ← le_div_iff₀ hlogr]
      constructor <;> intro h <;> linarith
    exact and_congr hL_iff hU_iff

end BioProblems.Proofs.EsaxerenonePKPD
