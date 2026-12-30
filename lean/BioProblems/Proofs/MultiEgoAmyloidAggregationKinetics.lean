import BioProblems.Statements.MultiEgoAmyloidAggregationKinetics

/-!
# Proofs for Multi-eGO: An In Silico Lens to Look into Protein Aggregation Kinetics at Atomic Resolution

Complete machine-checked Lean 4 proofs for Emanuele Scalone et al. (2022),
*PNAS* 119(26):e2203181119 (DOI:10.1073/pnas.2203181119, PMID:35737839, PMC9245614).
-/

namespace BioProblems.MultiEgoAmyloidAggregationKinetics

/-! ## Shared Elementary & Information-Theoretic Helpers -/

private lemma rpow_inv_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : k ≠ 0) :
    (x ^ ((1 : ℝ) / (k : ℝ))) ^ k = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hx)]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp [hkR]
  rw [h1, Real.rpow_one]

private lemma log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma log_lt_sub_one {x : ℝ} (hx : 0 < x) (hne : x ≠ 1) : Real.log x < x - 1 := by
  have hlog_ne : Real.log x ≠ 0 := by
    intro h0
    apply hne
    have h1 := congrArg Real.exp h0
    rw [Real.exp_log hx, Real.exp_zero] at h1
    exact h1
  have h := Real.add_one_lt_exp hlog_ne
  rw [Real.exp_log hx] at h
  linarith

private lemma kl_term_ge_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have h := log_le_sub_one (div_pos hq hp)
  have hmul : p * Real.log (q / p) ≤ p * (q / p - 1) :=
    mul_le_mul_of_nonneg_left h (le_of_lt hp)
  have hrhs : p * (q / p - 1) = q - p := by
    field_simp [ne_of_gt hp]
  have hlog_neg : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  rw [hlog_neg]
  linarith

private lemma kl_term_gt_sub {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < p * Real.log (p / q) := by
  have hdiv_ne : q / p ≠ 1 := by
    intro h1
    apply hne
    have := (div_eq_one_iff_eq (ne_of_gt hp)).mp h1
    exact this.symm
  have h := log_lt_sub_one (div_pos hq hp) hdiv_ne
  have hmul : p * Real.log (q / p) < p * (q / p - 1) :=
    mul_lt_mul_of_pos_left h hp
  have hrhs : p * (q / p - 1) = q - p := by
    field_simp [ne_of_gt hp]
  have hlog_neg : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  rw [hlog_neg]
  linarith

private lemma klDivergence_nonneg {m : ℕ} {pT pE : Fin m → ℝ}
    (hpT : ∀ k, 0 < pT k) (hpE : ∀ k, 0 < pE k)
    (hsumT : (∑ k, pT k) = 1) (hsumE : (∑ k, pE k) = 1) :
    0 ≤ klDivergence pT pE := by
  unfold klDivergence
  have hle : (∑ k : Fin m, (pT k - pE k)) ≤ ∑ k : Fin m, pT k * Real.log (pT k / pE k) := by
    refine Finset.sum_le_sum ?_
    intro k _
    exact kl_term_ge_sub (hpT k) (hpE k)
  rw [Finset.sum_sub_distrib, hsumT, hsumE, sub_self] at hle
  exact hle

private lemma klDivergence_eq_zero_iff {m : ℕ} {pT pE : Fin m → ℝ}
    (hpT : ∀ k, 0 < pT k) (hpE : ∀ k, 0 < pE k)
    (hsumT : (∑ k, pT k) = 1) (hsumE : (∑ k, pE k) = 1) :
    klDivergence pT pE = 0 ↔ pT = pE := by
  constructor
  · intro h0
    by_contra hne
    have hex : ∃ k : Fin m, pT k ≠ pE k := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨k0, hk0⟩
    have hlt : (∑ k : Fin m, (pT k - pE k)) < ∑ k : Fin m, pT k * Real.log (pT k / pE k) := by
      refine Finset.sum_lt_sum ?_ ⟨k0, Finset.mem_univ k0, kl_term_gt_sub (hpT k0) (hpE k0) hk0⟩
      intro k _
      exact kl_term_ge_sub (hpT k) (hpE k)
    rw [Finset.sum_sub_distrib, hsumT, hsumE, sub_self] at hlt
    unfold klDivergence at h0
    linarith
  · intro heq
    subst heq
    unfold klDivergence
    refine Finset.sum_eq_zero ?_
    intro k _
    rw [div_self (ne_of_gt (hpT k)), Real.log_one, mul_zero]

/-! ## Theorem 1: Multi-eGO Hybrid Hamiltonian Coercivity & Lennard-Jones 12-6 Mechanics -/

theorem solution_multi_ego_hamiltonian_coercivity_and_lj_mechanics :
    StatementMultiEgoHamiltonianCoercivityAndLJMechanics := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro epsN r0 r hr0 hr
    have hsq : ljNativePot epsN r0 r = epsN * (((r0 / r) ^ 6 - 1) ^ 2 - 1) := by
      unfold ljNativePot
      ring
    have hfac : ljNativePot epsN r0 r = epsN * (r0 / r) ^ 6 * ((r0 / r) ^ 6 - 2) := by
      unfold ljNativePot
      ring
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have h2pow : ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 2 :=
      rpow_inv_pow (by norm_num : (0 : ℝ) < 2) (by norm_num : (6 : ℕ) ≠ 0)
    have hratio_pos : 0 < r0 / r := div_pos hr0 hr
    have hcutoff_pos : 0 < r0 / (2 : ℝ) ^ ((1 : ℝ) / 6) := div_pos hr0 h2pos
    refine ⟨hsq, ?_, ?_, ?_, ?_, ?_⟩
    · intro heps
      rw [hsq]
      nlinarith [sq_nonneg ((r0 / r) ^ 6 - 1)]
    · intro heps
      rw [hsq]
      constructor
      · intro heq
        have h1 : ((r0 / r) ^ 6 - 1) ^ 2 = 0 := by nlinarith
        have h2 : (r0 / r) ^ 6 = 1 := by nlinarith [sq_eq_zero_iff.mp h1]
        have h3 : r0 / r = 1 := by
          have hpow : (r0 / r) ^ (6 : ℕ) = (1 : ℝ) ^ (6 : ℕ) := by simpa using h2
          exact (pow_left_inj₀ (le_of_lt hratio_pos) (by norm_num) (by norm_num : 6 ≠ 0)).mp hpow
        exact ((div_eq_one_iff_eq (ne_of_gt hr)).mp h3).symm
      · intro hreq
        subst hreq
        rw [div_self (ne_of_gt hr0)]
        ring
    · intro heps
      rw [hfac]
      have hpos : 0 < epsN * (r0 / r) ^ 6 := by positivity
      constructor
      · intro h0
        have hsub : (r0 / r) ^ 6 - 2 = 0 := by
          rcases mul_eq_zero.mp h0 with hbad | hok
          · linarith
          · exact hok
        have hpow : (r0 / r) ^ (6 : ℕ) = ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
          rw [h2pow]; linarith
        have hrat : r0 / r = (2 : ℝ) ^ ((1 : ℝ) / 6) :=
          (pow_left_inj₀ (le_of_lt hratio_pos) (le_of_lt h2pos) (by norm_num : 6 ≠ 0)).mp hpow
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have h2_ne : (2 : ℝ) ^ ((1 : ℝ) / 6) ≠ 0 := ne_of_gt h2pos
        field_simp [hr_ne, h2_ne] at hrat ⊢
        linarith
      · intro hreq
        rw [hreq]
        have hrat : r0 / (r0 / (2 : ℝ) ^ ((1 : ℝ) / 6)) = (2 : ℝ) ^ ((1 : ℝ) / 6) := by
          field_simp [ne_of_gt hr0, ne_of_gt h2pos]
        rw [hrat, h2pow]
        ring
    · intro heps hgt
      rw [hfac]
      have hrat_lt : r0 / r < (2 : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [div_lt_iff₀ hr]
        have hmul := mul_lt_mul_of_pos_right hgt h2pos
        have hsimp : r0 / (2 : ℝ) ^ ((1 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 6) = r0 := by
          field_simp [ne_of_gt h2pos]
        rw [hsimp] at hmul
        linarith
      have hpow_lt : (r0 / r) ^ (6 : ℕ) < 2 := by
        calc (r0 / r) ^ (6 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) :=
              (pow_lt_pow_iff_left₀ (le_of_lt hratio_pos) (le_of_lt h2pos) (by norm_num : 6 ≠ 0)).mpr hrat_lt
          _ = 2 := h2pow
      have hpos : 0 < epsN * (r0 / r) ^ 6 := by positivity
      nlinarith
    · intro heps hlt
      rw [hfac]
      have hrat_gt : (2 : ℝ) ^ ((1 : ℝ) / 6) < r0 / r := by
        rw [lt_div_iff₀ hr]
        have hmul := mul_lt_mul_of_pos_right hlt h2pos
        have hsimp : r0 / (2 : ℝ) ^ ((1 : ℝ) / 6) * (2 : ℝ) ^ ((1 : ℝ) / 6) = r0 := by
          field_simp [ne_of_gt h2pos]
        rw [hsimp] at hmul
        linarith
      have hpow_gt : 2 < (r0 / r) ^ (6 : ℕ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := h2pow.symm
          _ < (r0 / r) ^ (6 : ℕ) :=
              (pow_lt_pow_iff_left₀ (le_of_lt h2pos) (le_of_lt hratio_pos) (by norm_num : 6 ≠ 0)).mpr hrat_gt
      have hpos : 0 < epsN * (r0 / r) ^ 6 := by positivity
      nlinarith
  · intro epsN r0 r _ hr
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hd_div : HasDerivAt (fun x : ℝ => r0 / x) (-r0 / r ^ 2) r := by
      exact ((hasDerivAt_const r r0).div (hasDerivAt_id r) hr_ne).congr_deriv (by
        dsimp only [id]; field_simp [hr_ne]; ring)
    constructor
    · have hd12 : HasDerivAt (fun x : ℝ => (r0 / x) ^ 12) (12 * (r0 / r) ^ 11 * (-r0 / r ^ 2)) r := by
        exact ((hasDerivAt_pow 12 (r0 / r)).comp r hd_div).congr_deriv (by norm_num)
      have hd6 : HasDerivAt (fun x : ℝ => (r0 / x) ^ 6) (6 * (r0 / r) ^ 5 * (-r0 / r ^ 2)) r := by
        exact ((hasDerivAt_pow 6 (r0 / r)).comp r hd_div).congr_deriv (by norm_num)
      have hfull := (hd12.sub (hd6.const_mul 2)).const_mul epsN
      unfold ljNativePot
      exact hfull.congr_deriv (by field_simp [hr_ne]; ring)
    · have hd_pre : HasDerivAt (fun x : ℝ => 12 * epsN * r0 ^ 6 / x ^ 7)
          (-(12 * epsN * r0 ^ 6) * (7 * r ^ 6) / (r ^ 7) ^ 2) r := by
        exact ((hasDerivAt_const r (12 * epsN * r0 ^ 6)).div (hasDerivAt_pow 7 r)
          (pow_ne_zero 7 hr_ne)).congr_deriv (by ring)
      have hd6 : HasDerivAt (fun x : ℝ => (r0 / x) ^ 6) (6 * (r0 / r) ^ 5 * (-r0 / r ^ 2)) r := by
        exact ((hasDerivAt_pow 6 (r0 / r)).comp r hd_div).congr_deriv (by norm_num)
      have hd_br : HasDerivAt (fun x : ℝ => 1 - (r0 / x) ^ 6) (-(6 * (r0 / r) ^ 5 * (-r0 / r ^ 2))) r :=
        hd6.const_sub 1
      have hprod := hd_pre.mul hd_br
      exact hprod.congr_deriv (by field_simp [hr_ne]; ring)
  · intro epsN r0 heps hr0
    dsimp only
    have hr0_ne : r0 ≠ 0 := ne_of_gt hr0
    have hc_pos : (0 : ℝ) < (13 : ℝ) / 7 := by norm_num
    have hfac_pos : (0 : ℝ) < ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6) := by positivity
    have hfac_pow : (((13 : ℝ) / 7) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = 13 / 7 :=
      rpow_inv_pow hc_pos (by norm_num : (6 : ℕ) ≠ 0)
    have hfac_gt1 : (1 : ℝ) < ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6) := by
      have h1 : (1 : ℝ) ^ (6 : ℕ) < (((13 : ℝ) / 7) ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) := by
        rw [hfac_pow]; norm_num
      exact (pow_lt_pow_iff_left₀ (by norm_num) (le_of_lt hfac_pos) (by norm_num : 6 ≠ 0)).mp h1
    have hrat_pow : (r0 / (r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6))) ^ 6 = 7 / 13 := by
      have hsimp : r0 / (r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6)) =
          1 / ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6) := by
        field_simp [hr0_ne, ne_of_gt hfac_pos]
      rw [hsimp, div_pow, one_pow, hfac_pow]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_self hr0_ne]
      field_simp [hr0_ne]
      ring
    · nlinarith
    · rw [hrat_pow]
      ring
    · unfold ljNativePot
      have h12 : (r0 / (r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6))) ^ 12 = (7 / 13 : ℝ) ^ 2 := by
        have h : (r0 / (r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6))) ^ 12 =
            ((r0 / (r0 * ((13 : ℝ) / 7) ^ ((1 : ℝ) / 6))) ^ 6) ^ 2 := by ring
        rw [h, hrat_pow]
      rw [h12, hrat_pow]
      ring
  · intro nB nA nI nD nN nO Kr r r0 Kth th th0 Kimp nImp phi0Imp phiImp
      Kdih nDih psi0Dih psiDih epsN rNat0 rNat c12 rOth hKr hKth hKimp hKdih hNat hOth
    have hB : 0 ≤ ∑ i : Fin nB, Kr i * (r i - r0 i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hKr i) (sq_nonneg _))
    have hA : 0 ≤ ∑ i : Fin nA, Kth i * (th i - th0 i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (hKth i) (sq_nonneg _))
    have hI : 0 ≤ ∑ i : Fin nI, dihedralPot (Kimp i) (nImp i) (phi0Imp i) (phiImp i) := by
      refine Finset.sum_nonneg (fun i _ => ?_)
      unfold dihedralPot
      have hcos := Real.neg_one_le_cos ((nImp i : ℝ) * phiImp i - phi0Imp i)
      exact mul_nonneg (hKimp i) (by linarith)
    have hD : 0 ≤ ∑ i : Fin nD, dihedralPot (Kdih i) (nDih i) (psi0Dih i) (psiDih i) := by
      refine Finset.sum_nonneg (fun i _ => ?_)
      unfold dihedralPot
      have hcos := Real.neg_one_le_cos ((nDih i : ℝ) * psiDih i - psi0Dih i)
      exact mul_nonneg (hKdih i) (by linarith)
    have hN : -(∑ i : Fin nN, epsN i) ≤ ∑ i : Fin nN, ljNativePot (epsN i) (rNat0 i) (rNat i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hsq : ljNativePot (epsN i) (rNat0 i) (rNat i) =
          epsN i * (((rNat0 i / rNat i) ^ 6 - 1) ^ 2 - 1) := by
        unfold ljNativePot; ring
      rw [hsq]
      nlinarith [(hNat i).1, sq_nonneg ((rNat0 i / rNat i) ^ 6 - 1)]
    have hO : 0 ≤ ∑ i : Fin nO, excludedVolPot (c12 i) (rOth i) := by
      refine Finset.sum_nonneg (fun i _ => ?_)
      unfold excludedVolPot
      exact div_nonneg (hOth i).1 (pow_nonneg (le_of_lt (hOth i).2) 12)
    constructor
    · unfold multiEgoHamiltonian
      linarith
    · rintro ⟨j, hj⟩
      have hOpos : 0 < ∑ i : Fin nO, excludedVolPot (c12 i) (rOth i) := by
        refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · unfold excludedVolPot
          exact div_nonneg (hOth i).1 (pow_nonneg (le_of_lt (hOth i).2) 12)
        · unfold excludedVolPot
          exact div_pos hj (pow_pos (hOth j).2 12)
      unfold multiEgoHamiltonian
      linarith
  · intro K n phi0 theta hK
    unfold dihedralPot
    have hlo := Real.neg_one_le_cos ((n : ℝ) * theta - phi0)
    have hhi := Real.cos_le_one ((n : ℝ) * theta - phi0)
    constructor <;> nlinarith
  · intro x y R t epsN r0 c12
    have hse3 : atomPairDist (R x + t) (R y + t) = atomPairDist x y := by
      unfold atomPairDist
      have hsub : (R x + t) - (R y + t) = R (x - y) := by
        rw [add_sub_add_right_eq_sub, map_sub]
      rw [hsub, R.norm_map]
    have hsym : atomPairDist x y = atomPairDist y x := by
      unfold atomPairDist
      exact norm_sub_rev x y
    refine ⟨hse3, hsym, ?_, ?_⟩
    · rw [hse3]
    · rw [hse3]
  · intro alpha c12 r halpha hr
    unfold excludedVolPot
    have hpow : (alpha ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = alpha :=
      rpow_inv_pow halpha (by norm_num : (12 : ℕ) ≠ 0)
    rw [mul_pow, hpow]
    have ha_ne : alpha ≠ 0 := ne_of_gt halpha
    have hr_ne : r ≠ 0 := ne_of_gt hr
    field_simp [ha_ne, hr_ne]
  · have hpos : (0 : ℝ) < ((15 : ℝ) / 100) ^ ((1 : ℝ) / 12) := by positivity
    have hpow : (((15 : ℝ) / 100) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = 15 / 100 :=
      rpow_inv_pow (by norm_num : (0 : ℝ) < 15 / 100) (by norm_num : (12 : ℕ) ≠ 0)
    constructor
    · have h1 : (0.853 : ℝ) ^ (12 : ℕ) < (((15 : ℝ) / 100) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) := by
        rw [hpow]; norm_num
      exact (pow_lt_pow_iff_left₀ (by norm_num) (le_of_lt hpos) (by norm_num : 12 ≠ 0)).mp h1
    · have h2 : (((15 : ℝ) / 100) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) < (0.855 : ℝ) ^ (12 : ℕ) := by
        rw [hpow]; norm_num
      exact (pow_lt_pow_iff_left₀ (le_of_lt hpos) (by norm_num) (by norm_num : 12 ≠ 0)).mp h2

/-! ## Theorem 2: Logarithmic Native Contact Energy Scaling Eq. `[1]` -/

theorem solution_logarithmic_native_contact_scaling_eq1 :
    StatementLogarithmicNativeContactScalingEq1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eps Pth P heps hPth_pos hPth_lt hP_pos
    have hlog_neg : Real.log Pth < 0 := Real.log_neg hPth_pos hPth_lt
    have hlog_ne : Real.log Pth ≠ 0 := ne_of_lt hlog_neg
    have hTeff_pos : 0 < effectiveContactTemp eps Pth := by
      unfold effectiveContactTemp
      exact div_pos heps (by linarith)
    have hboltz : nativeContactEnergyEq1 eps Pth P =
        effectiveContactTemp eps Pth * Real.log (P / Pth) := by
      unfold nativeContactEnergyEq1 effectiveContactTemp
      rw [Real.log_div (ne_of_gt hP_pos) (ne_of_gt hPth_pos)]
      field_simp [hlog_ne]
      ring
    refine ⟨?_, ?_, hTeff_pos, hboltz, ?_⟩
    · unfold nativeContactEnergyEq1
      rw [Real.log_one]
      ring
    · unfold nativeContactEnergyEq1
      rw [div_self hlog_ne]
      ring
    · rw [hboltz]
      have hdiv : effectiveContactTemp eps Pth * Real.log (P / Pth) /
          effectiveContactTemp eps Pth = Real.log (P / Pth) := by
        field_simp [ne_of_gt hTeff_pos]
      rw [hdiv, Real.exp_log (div_pos hP_pos hPth_pos)]
      field_simp [ne_of_gt hPth_pos]
  · intro eps Pth P heps hPth_pos hPth_lt hP_pos
    have hlog_neg : Real.log Pth < 0 := Real.log_neg hPth_pos hPth_lt
    have hTeff_pos : 0 < effectiveContactTemp eps Pth := by
      unfold effectiveContactTemp
      exact div_pos heps (by linarith)
    have hboltz : nativeContactEnergyEq1 eps Pth P =
        effectiveContactTemp eps Pth * Real.log (P / Pth) := by
      unfold nativeContactEnergyEq1 effectiveContactTemp
      rw [Real.log_div (ne_of_gt hP_pos) (ne_of_gt hPth_pos)]
      field_simp [ne_of_lt hlog_neg]
      ring
    constructor
    · rintro ⟨hgt, hlt⟩
      have h1 : 1 < P / Pth := (one_lt_div hPth_pos).mpr hgt
      have hpos : 0 < nativeContactEnergyEq1 eps Pth P := by
        rw [hboltz]
        exact mul_pos hTeff_pos (Real.log_pos h1)
      have hlogP_neg : Real.log P < 0 := Real.log_neg hP_pos hlt
      have hfrac_pos : 0 < Real.log P / Real.log Pth :=
        div_pos_of_neg_of_neg hlogP_neg hlog_neg
      have hupper : nativeContactEnergyEq1 eps Pth P < eps := by
        unfold nativeContactEnergyEq1
        nlinarith
      exact ⟨hpos, hupper⟩
    · intro hlt
      rw [hboltz]
      have h1 : P / Pth < 1 := (div_lt_one hPth_pos).mpr hlt
      have hln : Real.log (P / Pth) < 0 := Real.log_neg (div_pos hP_pos hPth_pos) h1
      exact mul_neg_of_pos_of_neg hTeff_pos hln
  · intro eps Pth P1 P2 heps hPth_pos hPth_lt hP1_pos hP1_lt
    have hlog_neg : Real.log Pth < 0 := Real.log_neg hPth_pos hPth_lt
    have hlog_ne : Real.log Pth ≠ 0 := ne_of_lt hlog_neg
    have hP2_pos : 0 < P2 := lt_trans hP1_pos hP1_lt
    have hdiff : nativeContactEnergyEq1 eps Pth P2 - nativeContactEnergyEq1 eps Pth P1 =
        effectiveContactTemp eps Pth * Real.log (P2 / P1) := by
      unfold nativeContactEnergyEq1 effectiveContactTemp
      rw [Real.log_div (ne_of_gt hP2_pos) (ne_of_gt hP1_pos)]
      field_simp [hlog_ne]
      ring
    have hTeff_pos : 0 < effectiveContactTemp eps Pth := by
      unfold effectiveContactTemp
      exact div_pos heps (by linarith)
    have hpos : 0 < effectiveContactTemp eps Pth * Real.log (P2 / P1) :=
      mul_pos hTeff_pos (Real.log_pos ((one_lt_div hP1_pos).mpr hP1_lt))
    exact ⟨by linarith, hdiff⟩
  · intro eps Pth1 Pth2 P heps hPth1_pos hPth1_lt hPth2_lt hP_lt
    have hPth2_pos : 0 < Pth2 := lt_trans hPth1_pos hPth1_lt
    have hPth2_lt1 : Pth2 < 1 := lt_trans hPth2_lt hP_lt
    have hPth1_lt1 : Pth1 < 1 := lt_trans hPth1_lt hPth2_lt1
    have hP_pos : 0 < P := lt_trans hPth2_pos hPth2_lt
    have hl1 : Real.log Pth1 < Real.log Pth2 := Real.log_lt_log hPth1_pos hPth1_lt
    have hl2 : Real.log Pth2 < 0 := Real.log_neg hPth2_pos hPth2_lt1
    have hl1_neg : Real.log Pth1 < 0 := lt_trans hl1 hl2
    have hlP_neg : Real.log P < 0 := Real.log_neg hP_pos hP_lt
    have hdiv_lt : Real.log P / Real.log Pth1 < Real.log P / Real.log Pth2 := by
      have hpos1 : 0 < -Real.log Pth2 := by linarith
      have hpos2 : -Real.log Pth2 < -Real.log Pth1 := by linarith
      have hnum : 0 < -Real.log P := by linarith
      have h := div_lt_div_of_pos_left hnum hpos1 hpos2
      have heq1 : (-Real.log P) / (-Real.log Pth1) = Real.log P / Real.log Pth1 := by
        field_simp [ne_of_lt hl1_neg]
      have heq2 : (-Real.log P) / (-Real.log Pth2) = Real.log P / Real.log Pth2 := by
        field_simp [ne_of_lt hl2]
      linarith
    unfold nativeContactEnergyEq1
    nlinarith
  · intro eps Pth P heps hPth_pos hPth_lt hP_pos
    have hlog_neg : Real.log Pth < 0 := Real.log_neg hPth_pos hPth_lt
    have hlog_ne : Real.log Pth ≠ 0 := ne_of_lt hlog_neg
    have hP_ne : P ≠ 0 := ne_of_gt hP_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd_log := Real.hasDerivAt_log hP_ne
      have hd_div := hd_log.div_const (Real.log Pth)
      have hd_sub := hd_div.const_sub 1
      have hd_mul := hd_sub.const_mul eps
      unfold nativeContactEnergyEq1
      exact hd_mul.congr_deriv (by field_simp [hP_ne, hlog_ne])
    · have hd_den : HasDerivAt (fun x : ℝ => x * (-Real.log Pth)) (-Real.log Pth) P := by
        simpa using (hasDerivAt_id P).mul_const (-Real.log Pth)
      have hden_ne : P * (-Real.log Pth) ≠ 0 := mul_ne_zero hP_ne (by linarith)
      have hd_div := (hasDerivAt_const P eps).div hd_den hden_ne
      exact hd_div.congr_deriv (by field_simp [hP_ne, hlog_ne]; ring)
    · exact div_pos heps (mul_pos hP_pos (by linarith))
    · have hpos : 0 < eps / (P ^ 2 * (-Real.log Pth)) :=
        div_pos heps (mul_pos (pow_pos hP_pos 2) (by linarith))
      linarith
  · intro eps Pth P heps hPth_pos hPth_lt hPth_lt_P hP_lt
    have hP_pos : 0 < P := lt_trans hPth_pos hPth_lt_P
    have h1mPth : 0 < 1 - Pth := by linarith
    let t : ℝ := (P - Pth) / (1 - Pth)
    have ht_pos : 0 < t := div_pos (by linarith) h1mPth
    have h1mt_pos : 0 < 1 - t := by
      have : 1 - t = (1 - P) / (1 - Pth) := by
        dsimp only [t]; field_simp [ne_of_gt h1mPth]; ring
      rw [this]
      exact div_pos (by linarith) h1mPth
    have hPth_div_ne : Pth / P ≠ 1 := ne_of_lt ((div_lt_one hP_pos).mpr hPth_lt_P)
    have hone_div_ne : 1 / P ≠ 1 := ne_of_gt ((one_lt_div hP_pos).mpr hP_lt)
    have h1 := log_lt_sub_one (div_pos hPth_pos hP_pos) hPth_div_ne
    have h2 := log_lt_sub_one (div_pos (by norm_num) hP_pos) hone_div_ne
    have hm1 : (1 - t) * Real.log (Pth / P) < (1 - t) * (Pth / P - 1) :=
      mul_lt_mul_of_pos_left h1 h1mt_pos
    have hm2 : t * Real.log (1 / P) < t * (1 / P - 1) :=
      mul_lt_mul_of_pos_left h2 ht_pos
    have hcomb : (1 - t) * (Pth / P - 1) + t * (1 / P - 1) = 0 := by
      dsimp only [t]
      field_simp [ne_of_gt h1mPth, ne_of_gt hP_pos]
      ring
    have hlhs : (1 - t) * Real.log (Pth / P) + t * Real.log (1 / P) =
        (1 - t) * Real.log Pth - Real.log P := by
      rw [Real.log_div (ne_of_gt hPth_pos) (ne_of_gt hP_pos),
          Real.log_div one_ne_zero (ne_of_gt hP_pos), Real.log_one]
      ring
    have hlog_ineq : (1 - t) * Real.log Pth < Real.log P := by linarith
    have hlogPth_neg : Real.log Pth < 0 := Real.log_neg hPth_pos hPth_lt
    have hdiv_ineq : Real.log P / Real.log Pth < 1 - t := by
      rw [div_lt_iff_of_neg hlogPth_neg]
      linarith
    unfold linearContactEnergy nativeContactEnergyEq1
    change eps * t < eps * (1 - Real.log P / Real.log Pth)
    nlinarith
  · intro eps Pth alpha hPth_pos hPth_lt
    unfold nativeContactEnergyEq1
    rw [Real.log_rpow hPth_pos]
    have hlog_ne : Real.log Pth ≠ 0 := ne_of_lt (Real.log_neg hPth_pos hPth_lt)
    field_simp [hlog_ne]
    ring
  · intro eps heps
    have h9 : Real.log ((9 : ℝ) / 100) = 2 * Real.log ((3 : ℝ) / 10) := by
      have hsq : ((9 : ℝ) / 100) = ((3 : ℝ) / 10) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    have h3ne : Real.log ((3 : ℝ) / 10) ≠ 0 :=
      ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
    have hnat : nativeContactEnergyEq1 eps (9 / 100) (3 / 10) = eps / 2 := by
      unfold nativeContactEnergyEq1
      rw [h9]
      field_simp [h3ne]
      ring
    have hlin : linearContactEnergy eps (9 / 100) (3 / 10) = (3 / 13 : ℝ) * eps := by
      unfold linearContactEnergy
      ring
    refine ⟨hnat, hlin, ?_⟩
    rw [hnat, hlin]
    linarith

/-! ## Theorem 3: Published Erratum 1 (`ueqn2` Ramachandran Entropy) & Reweighting (`ueqn3`) -/

private lemma klDivergence2D_pos_of_ne {m1 m2 : ℕ} {pT pE : Fin m1 → Fin m2 → ℝ}
    (hpT : ∀ i j, 0 < pT i j) (hpE : ∀ i j, 0 < pE i j)
    (hsumT : (∑ i : Fin m1, ∑ j : Fin m2, pT i j) = 1)
    (hsumE : (∑ i : Fin m1, ∑ j : Fin m2, pE i j) = 1)
    (hne : ∃ i j, pT i j ≠ pE i j) :
    0 < klDivergence2D pT pE := by
  rcases hne with ⟨i0, j0, hij⟩
  unfold klDivergence2D
  have houter : (∑ i : Fin m1, ∑ j : Fin m2, (pT i j - pE i j)) <
      ∑ i : Fin m1, ∑ j : Fin m2, pT i j * Real.log (pT i j / pE i j) := by
    refine Finset.sum_lt_sum ?_ ⟨i0, Finset.mem_univ i0, ?_⟩
    · intro i _
      refine Finset.sum_le_sum (fun j _ => kl_term_ge_sub (hpT i j) (hpE i j))
    · refine Finset.sum_lt_sum (fun j _ => kl_term_ge_sub (hpT i0 j) (hpE i0 j))
        ⟨j0, Finset.mem_univ j0, kl_term_gt_sub (hpT i0 j0) (hpE i0 j0) hij⟩
  have hsub0 : (∑ i : Fin m1, ∑ j : Fin m2, (pT i j - pE i j)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [hsumT, hsumE, sub_self]
  linarith

private lemma reweightedRamachandran2D_sum_one {m1 m2 : ℕ}
    (kBT : ℝ) (p0 : Fin m1 → Fin m2 → ℝ)
    (dVphi : Fin m1 → ℝ) (dVpsi : Fin m2 → ℝ)
    (hp0 : ∀ i j, 0 < p0 i j) (hne : Nonempty (Fin m1) ∧ Nonempty (Fin m2)) :
    (∑ i : Fin m1, ∑ j : Fin m2, reweightedRamachandran2D kBT p0 dVphi dVpsi i j) = 1 := by
  rcases hne with ⟨⟨i0⟩, ⟨j0⟩⟩
  let Z : ℝ := ∑ i : Fin m1, ∑ j : Fin m2, p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT)
  have hZpos : 0 < Z := by
    dsimp only [Z]
    refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (le_of_lt (hp0 i j)) (le_of_lt (Real.exp_pos _))))
      ⟨i0, Finset.mem_univ i0, Finset.sum_pos' (fun j _ =>
        mul_nonneg (le_of_lt (hp0 i0 j)) (le_of_lt (Real.exp_pos _)))
        ⟨j0, Finset.mem_univ j0, mul_pos (hp0 i0 j0) (Real.exp_pos _)⟩⟩
  unfold reweightedRamachandran2D
  change (∑ i : Fin m1, ∑ j : Fin m2, (p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT)) / Z) = 1
  simp_rw [← Finset.sum_div]
  exact div_self (ne_of_gt hZpos)

theorem solution_published_erratum_ramachandran_entropy_eq2 :
    StatementPublishedErratumRamachandranEntropyEq2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pT pE hpT hlt
    unfold ramachandranPrintedEq2
    have hdiv_lt : pT / pE < 1 := (div_lt_one (lt_trans hpT hlt)).mpr hlt
    exact mul_neg_of_pos_of_neg hpT (Real.log_neg (div_pos hpT (lt_trans hpT hlt)) hdiv_lt)
  · intro m pT pE hpT hpE hsumT hsumE hne
    constructor
    · by_contra hno
      push Not at hno
      have hge : ∀ k : Fin m, pE k ≤ pT k := by
        intro k
        by_contra hlt
        push Not at hlt
        have hneg : ramachandranPrintedEq2 (pT k) (pE k) < 0 := by
          unfold ramachandranPrintedEq2
          exact mul_neg_of_pos_of_neg (hpT k)
            (Real.log_neg (div_pos (hpT k) (hpE k)) ((div_lt_one (hpE k)).mpr hlt))
        linarith [hno k]
      have hsum_zero : (∑ k : Fin m, (pT k - pE k)) = 0 := by
        rw [Finset.sum_sub_distrib, hsumT, hsumE, sub_self]
      have heq_each := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hge k))).mp hsum_zero
      apply hne
      funext k
      have hk := heq_each k (Finset.mem_univ k)
      linarith
    · by_contra hno
      push Not at hno
      have hle : ∀ k : Fin m, pT k ≤ pE k := by
        intro k
        by_contra hlt
        push Not at hlt
        have hpos : 0 < ramachandranPrintedEq2 (pT k) (pE k) := by
          unfold ramachandranPrintedEq2
          exact mul_pos (hpT k) (Real.log_pos ((one_lt_div (hpE k)).mpr hlt))
        linarith [hno k]
      have hsum_zero : (∑ k : Fin m, (pE k - pT k)) = 0 := by
        rw [Finset.sum_sub_distrib, hsumE, hsumT, sub_self]
      have heq_each := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sub_nonneg.mpr (hle k))).mp hsum_zero
      apply hne
      funext k
      have hk := heq_each k (Finset.mem_univ k)
      linarith
  · intro m pT pE hpT hpE hsumT hsumE
    have hkl_nn := klDivergence_nonneg hpT hpE hsumT hsumE
    have hkl_eq := klDivergence_eq_zero_iff hpT hpE hsumT hsumE
    have hdecomp : crossEntropy pT pE = shannonEntropy pT + klDivergence pT pE := by
      unfold crossEntropy shannonEntropy klDivergence
      have hterm : ∀ k : Fin m,
          pT k * Real.log (pT k / pE k) = pT k * Real.log (pT k) - pT k * Real.log (pE k) := by
        intro k
        rw [Real.log_div (ne_of_gt (hpT k)) (ne_of_gt (hpE k))]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib]
      ring
    refine ⟨hkl_nn, hkl_eq, hdecomp, by linarith, ?_⟩
    intro hlt1
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      subst hm0
      simp at hsumT
    let k0 : Fin m := ⟨0, hm_pos⟩
    have hHpos : 0 < shannonEntropy pT := by
      unfold shannonEntropy
      have hneg : (∑ k : Fin m, pT k * Real.log (pT k)) < 0 := by
        have hpos_neg : 0 < ∑ k : Fin m, -(pT k * Real.log (pT k)) := by
          refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ k0, ?_⟩
          · have hl : Real.log (pT k) < 0 := Real.log_neg (hpT k) (hlt1 k)
            nlinarith [hpT k]
          · have hl : Real.log (pT k0) < 0 := Real.log_neg (hpT k0) (hlt1 k0)
            nlinarith [hpT k0]
        rw [Finset.sum_neg_distrib] at hpos_neg
        linarith
      linarith
    exact ⟨hHpos, by linarith⟩
  · refine ⟨?_, ?_, ?_⟩
    · unfold ramachandranPrintedEq2
      have h1 : Real.log (((1 : ℝ) / 4) / (3 / 4)) < 0 :=
        Real.log_neg (by norm_num) (by norm_num)
      linarith
    · unfold klDivergence
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : ((1 : ℝ) / 4) / (3 / 4) = 1 / 3 := by norm_num
      have h2 : ((3 : ℝ) / 4) / (1 / 4) = 3 := by norm_num
      rw [h1, h2, Real.log_div one_ne_zero (by norm_num), Real.log_one]
      ring
    · unfold klDivergence
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : ((1 : ℝ) / 4) / (3 / 4) = 1 / 3 := by norm_num
      have h2 : ((3 : ℝ) / 4) / (1 / 4) = 3 := by norm_num
      rw [h1, h2, Real.log_div one_ne_zero (by norm_num), Real.log_one]
      have hl3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      linarith
  · intro M kBT Vphi Vpsi _
    have htele : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
        (∑ r : Fin n, (f r.succ - f r.castSucc)) = f (Fin.last n) - f 0 := by
      intro n
      induction n with
      | zero =>
        intro f
        simp
      | succ k ih =>
        intro f
        rw [Fin.sum_univ_castSucc]
        have hih := ih (fun i => f i.castSucc)
        simp only [Fin.castSucc_zero, Fin.succ_castSucc] at hih ⊢
        rw [hih, Fin.succ_last]
        ring
    unfold boltzmannReweightEq3
    rw [← Real.exp_sum]
    congr 1
    have hrewrite :
        (∑ r : Fin M, -((Vphi r.succ + Vpsi r.succ) - (Vphi r.castSucc + Vpsi r.castSucc)) / kBT) =
        ∑ r : Fin M, ((-(Vphi r.succ + Vpsi r.succ) / kBT) - (-(Vphi r.castSucc + Vpsi r.castSucc) / kBT)) := by
      refine Finset.sum_congr rfl (fun r _ => by ring)
    rw [hrewrite, htele M (fun i => -(Vphi i + Vpsi i) / kBT)]
    ring
  · intro m1 m2 kBT c1 c2 p0 dVphi dVpsi a1 a2 b1 b2 _ hp0
    constructor
    · unfold reweightedRamachandran2D
      have hshift : ∀ (i : Fin m1) (j : Fin m2),
          p0 i j * Real.exp (-((dVphi i + c1) + (dVpsi j + c2)) / kBT) =
            Real.exp (-(c1 + c2) / kBT) * (p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT)) := by
        intro i j
        have harg : -((dVphi i + c1) + (dVpsi j + c2)) / kBT =
            -(c1 + c2) / kBT + -(dVphi i + dVpsi j) / kBT := by ring
        rw [harg, Real.exp_add]
        ring
      simp_rw [hshift, ← Finset.mul_sum]
      have hc_ne : Real.exp (-(c1 + c2) / kBT) ≠ 0 := ne_of_gt (Real.exp_pos _)
      rw [mul_div_mul_left _ _ hc_ne]
    · unfold ramachandranCrossRatio reweightedRamachandran2D
      set Z : ℝ := ∑ i : Fin m1, ∑ j : Fin m2, p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT)
      have hZpos : 0 < Z := by
        dsimp only [Z]
        refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ =>
          mul_nonneg (le_of_lt (hp0 i j)) (le_of_lt (Real.exp_pos _))))
          ⟨a1, Finset.mem_univ a1, Finset.sum_pos' (fun j _ =>
            mul_nonneg (le_of_lt (hp0 a1 j)) (le_of_lt (Real.exp_pos _)))
            ⟨b1, Finset.mem_univ b1, mul_pos (hp0 a1 b1) (Real.exp_pos _)⟩⟩
      have hZne : Z ≠ 0 := ne_of_gt hZpos
      have hexp_eq :
          Real.exp (-(dVphi a1 + dVpsi b1) / kBT) * Real.exp (-(dVphi a2 + dVpsi b2) / kBT) =
          Real.exp (-(dVphi a1 + dVpsi b2) / kBT) * Real.exp (-(dVphi a2 + dVpsi b1) / kBT) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hden_ne : Real.exp (-(dVphi a1 + dVpsi b2) / kBT) *
          Real.exp (-(dVphi a2 + dVpsi b1) / kBT) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _))
      have hp12_ne : p0 a1 b2 ≠ 0 := ne_of_gt (hp0 a1 b2)
      have hp21_ne : p0 a2 b1 ≠ 0 := ne_of_gt (hp0 a2 b1)
      have hrew_num :
          (p0 a1 b1 * Real.exp (-(dVphi a1 + dVpsi b1) / kBT) / Z) *
            (p0 a2 b2 * Real.exp (-(dVphi a2 + dVpsi b2) / kBT) / Z) =
          (p0 a1 b1 * p0 a2 b2) *
            (Real.exp (-(dVphi a1 + dVpsi b1) / kBT) * Real.exp (-(dVphi a2 + dVpsi b2) / kBT)) / Z ^ 2 := by
        ring
      have hrew_den :
          (p0 a1 b2 * Real.exp (-(dVphi a1 + dVpsi b2) / kBT) / Z) *
            (p0 a2 b1 * Real.exp (-(dVphi a2 + dVpsi b1) / kBT) / Z) =
          (p0 a1 b2 * p0 a2 b1) *
            (Real.exp (-(dVphi a1 + dVpsi b2) / kBT) * Real.exp (-(dVphi a2 + dVpsi b1) / kBT)) / Z ^ 2 := by
        ring
      rw [hrew_num, hrew_den, hexp_eq]
      field_simp [hZne, hden_ne, hp12_ne, hp21_ne]
  · intro m1 m2 kBT pT p0 dVphi dVpsi hkBT hpT hp0 hsumT hcr_ne
    rcases hcr_ne with ⟨a1, a2, b1, b2, hcr⟩
    have hZpos : 0 < ∑ i : Fin m1, ∑ j : Fin m2, p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT) := by
      refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg (fun j _ =>
        mul_nonneg (le_of_lt (hp0 i j)) (le_of_lt (Real.exp_pos _))))
        ⟨a1, Finset.mem_univ a1, Finset.sum_pos' (fun j _ =>
          mul_nonneg (le_of_lt (hp0 a1 j)) (le_of_lt (Real.exp_pos _)))
          ⟨b1, Finset.mem_univ b1, mul_pos (hp0 a1 b1) (Real.exp_pos _)⟩⟩
    have hpE_pos : ∀ i j, 0 < reweightedRamachandran2D kBT p0 dVphi dVpsi i j := by
      intro i j
      unfold reweightedRamachandran2D
      exact div_pos (mul_pos (hp0 i j) (Real.exp_pos _)) hZpos
    have hsumE : (∑ i : Fin m1, ∑ j : Fin m2, reweightedRamachandran2D kBT p0 dVphi dVpsi i j) = 1 :=
      reweightedRamachandran2D_sum_one kBT p0 dVphi dVpsi hp0 ⟨⟨a1⟩, ⟨b1⟩⟩
    have hcr_inv : ramachandranCrossRatio (reweightedRamachandran2D kBT p0 dVphi dVpsi) a1 a2 b1 b2 =
        ramachandranCrossRatio p0 a1 a2 b1 b2 := by
      unfold ramachandranCrossRatio reweightedRamachandran2D
      set Z : ℝ := ∑ i : Fin m1, ∑ j : Fin m2, p0 i j * Real.exp (-(dVphi i + dVpsi j) / kBT)
      have hZne : Z ≠ 0 := ne_of_gt hZpos
      have hexp_eq :
          Real.exp (-(dVphi a1 + dVpsi b1) / kBT) * Real.exp (-(dVphi a2 + dVpsi b2) / kBT) =
          Real.exp (-(dVphi a1 + dVpsi b2) / kBT) * Real.exp (-(dVphi a2 + dVpsi b1) / kBT) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hden_ne : Real.exp (-(dVphi a1 + dVpsi b2) / kBT) *
          Real.exp (-(dVphi a2 + dVpsi b1) / kBT) ≠ 0 :=
        mul_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _))
      have h1 :
          (p0 a1 b1 * Real.exp (-(dVphi a1 + dVpsi b1) / kBT) / Z) *
            (p0 a2 b2 * Real.exp (-(dVphi a2 + dVpsi b2) / kBT) / Z) =
          (p0 a1 b1 * p0 a2 b2) *
            (Real.exp (-(dVphi a1 + dVpsi b1) / kBT) * Real.exp (-(dVphi a2 + dVpsi b2) / kBT)) / Z ^ 2 := by
        ring
      have h2 :
          (p0 a1 b2 * Real.exp (-(dVphi a1 + dVpsi b2) / kBT) / Z) *
            (p0 a2 b1 * Real.exp (-(dVphi a2 + dVpsi b1) / kBT) / Z) =
          (p0 a1 b2 * p0 a2 b1) *
            (Real.exp (-(dVphi a1 + dVpsi b2) / kBT) * Real.exp (-(dVphi a2 + dVpsi b1) / kBT)) / Z ^ 2 := by
        ring
      rw [h1, h2, hexp_eq]
      field_simp [hZne, hden_ne, ne_of_gt (hp0 a1 b2), ne_of_gt (hp0 a2 b1)]
    have hne : ∃ i j, pT i j ≠ reweightedRamachandran2D kBT p0 dVphi dVpsi i j := by
      by_contra hall
      push Not at hall
      have hfun : pT = reweightedRamachandran2D kBT p0 dVphi dVpsi := by
        funext i j; exact hall i j
      apply hcr
      rw [hfun, hcr_inv]
    exact klDivergence2D_pos_of_ne hpT hpE_pos hsumT hsumE hne

/-! ## Theorem 4: Published Erratum 2 (`ueqn4` Kish Effective Sample Size Vacuity & Trust Region) -/

private lemma sum_sq_sub_mean_sq {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) :
    (∑ i : Fin N, (w i - weightMean w) ^ 2) =
      (∑ i : Fin N, w i ^ 2) - (∑ i : Fin N, w i) ^ 2 / (N : ℝ) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hexp : ∀ i : Fin N,
      (w i - weightMean w) ^ 2 = w i ^ 2 - 2 * weightMean w * w i + (weightMean w) ^ 2 := by
    intro i; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold weightMean
  field_simp [hNR]
  ring

private lemma kish_cauchy_schwarz {N : ℕ} (hN : 0 < N) (w : Fin N → ℝ) :
    (∑ i : Fin N, w i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, w i ^ 2 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hvar_nn : 0 ≤ ∑ i : Fin N, (w i - weightMean w) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rw [sum_sq_sub_mean_sq hN w] at hvar_nn
  have hdiv : (∑ i : Fin N, w i) ^ 2 / (N : ℝ) ≤ ∑ i : Fin N, w i ^ 2 := by linarith
  have hmul := (div_le_iff₀ hNR).mp hdiv
  linarith

private lemma kish_lower_le {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i : Fin N, w i ^ 2) ≤ (∑ i : Fin N, w i) ^ 2 := by
  have hle : ∀ i : Fin N, w i ^ 2 ≤ w i * (∑ j : Fin N, w j) := by
    intro i
    have hsum : w i ≤ ∑ j : Fin N, w j :=
      Finset.single_le_sum (fun j _ => le_of_lt (hw j)) (Finset.mem_univ i)
    have : w i * w i ≤ w i * (∑ j : Fin N, w j) := mul_le_mul_of_nonneg_left hsum (le_of_lt (hw i))
    simpa [sq] using this
  calc (∑ i : Fin N, w i ^ 2) ≤ ∑ i : Fin N, w i * (∑ j : Fin N, w j) :=
        Finset.sum_le_sum (fun i _ => hle i)
    _ = (∑ i : Fin N, w i) * (∑ j : Fin N, w j) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin N, w i) ^ 2 := (sq _).symm

private lemma kish_lower_lt {N : ℕ} (hN2 : 2 ≤ N) (w : Fin N → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i : Fin N, w i ^ 2) < (∑ i : Fin N, w i) ^ 2 := by
  have hlt : ∀ i : Fin N, w i ^ 2 < w i * (∑ j : Fin N, w j) := by
    intro i
    have hex : ∃ j : Fin N, j ≠ i := by
      by_cases h0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this
        omega
    rcases hex with ⟨j, hji⟩
    have hpair : w i + w j ≤ ∑ k : Fin N, w k := by
      have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (hw k))
      rw [Finset.sum_pair (Ne.symm hji)] at hsum_le
      exact hsum_le
    have hwi_lt : w i < ∑ k : Fin N, w k := by linarith [hw j]
    have : w i * w i < w i * (∑ k : Fin N, w k) := mul_lt_mul_of_pos_left hwi_lt (hw i)
    simpa [sq] using this
  let i0 : Fin N := ⟨0, by omega⟩
  calc (∑ i : Fin N, w i ^ 2) < ∑ i : Fin N, w i * (∑ j : Fin N, w j) :=
        Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i)) ⟨i0, Finset.mem_univ i0, hlt i0⟩
    _ = (∑ i : Fin N, w i) * (∑ j : Fin N, w j) := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : Fin N, w i) ^ 2 := (sq _).symm

theorem solution_published_erratum_kish_effective_sample_size_eq4 :
    StatementPublishedErratumKishEffectiveSampleSizeEq4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N w hN hw
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let i0 : Fin N := ⟨0, hN⟩
    have hS2pos : 0 < ∑ i : Fin N, w i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (hw i0)⟩
    have hge1 : 1 ≤ kishNeffPrintedEq4 w := by
      unfold kishNeffPrintedEq4
      exact (one_le_div hS2pos).mpr (kish_lower_le w hw)
    have hleN : kishNeffPrintedEq4 w ≤ (N : ℝ) := by
      unfold kishNeffPrintedEq4
      exact (div_le_iff₀ hS2pos).mpr (by linarith [kish_cauchy_schwarz hN w])
    refine ⟨hge1, hleN, ?_, by linarith, ?_⟩
    · intro hN2
      unfold kishNeffPrintedEq4
      exact (one_lt_div hS2pos).mpr (kish_lower_lt hN2 w hw)
    · constructor
      · intro heq
        unfold kishNeffPrintedEq4 at heq
        have hmul : (∑ i : Fin N, w i) ^ 2 = (N : ℝ) * ∑ i : Fin N, w i ^ 2 := by
          have := (div_eq_iff (ne_of_gt hS2pos)).mp heq
          linarith
        have hvar0 : (∑ i : Fin N, (w i - weightMean w) ^ 2) = 0 := by
          rw [sum_sq_sub_mean_sq hN w, hmul]
          field_simp [ne_of_gt hNR]
          ring
        have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hvar0
        intro i j
        have hi := sq_eq_zero_iff.mp (heach i (Finset.mem_univ i))
        have hj := sq_eq_zero_iff.mp (heach j (Finset.mem_univ j))
        linarith
      · intro hconst
        let c := w i0
        have hw_eq : ∀ i : Fin N, w i = c := fun i => hconst i i0
        unfold kishNeffPrintedEq4
        simp_rw [hw_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc_ne : c ≠ 0 := ne_of_gt (hw i0)
        field_simp [hc_ne, ne_of_gt hNR]
  · intro N kBT dV hN _
    have hw : ∀ i : Fin N, 0 < Real.exp (-dV i / kBT) := fun i => Real.exp_pos _
    let i0 : Fin N := ⟨0, hN⟩
    have hS2pos : 0 < ∑ i : Fin N, (Real.exp (-dV i / kBT)) ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (hw i0)⟩
    have hge1 : 1 ≤ kishNeffPrintedEq4 (fun i => Real.exp (-dV i / kBT)) := by
      unfold kishNeffPrintedEq4
      exact (one_le_div hS2pos).mpr (kish_lower_le _ hw)
    linarith
  · intro N w c hN hw hc
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let i0 : Fin N := ⟨0, hN⟩
    have hS2pos : 0 < ∑ i : Fin N, w i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (hw i0)⟩
    have hNS2pos : 0 < (N : ℝ) * ∑ i : Fin N, w i ^ 2 := mul_pos hNR hS2pos
    have hphi_eq : kishEffectiveFraction w = kishNeffPrintedEq4 w / (N : ℝ) := by
      unfold kishEffectiveFraction kishNeffPrintedEq4
      field_simp [ne_of_gt hNR, ne_of_gt hS2pos]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hphi_eq]
      have hge1 : 1 ≤ kishNeffPrintedEq4 w := by
        unfold kishNeffPrintedEq4
        exact (one_le_div hS2pos).mpr (kish_lower_le w hw)
      exact div_le_div_of_nonneg_right hge1 (le_of_lt hNR)
    · unfold kishEffectiveFraction
      exact (div_le_one hNS2pos).mpr (kish_cauchy_schwarz hN w)
    · intro hN2
      rw [hphi_eq]
      have hgt1 : 1 < kishNeffPrintedEq4 w := by
        unfold kishNeffPrintedEq4
        exact (one_lt_div hS2pos).mpr (kish_lower_lt hN2 w hw)
      exact div_lt_div_of_pos_right hgt1 hNR
    · constructor
      · intro heq
        unfold kishEffectiveFraction at heq
        have hmul : (∑ i : Fin N, w i) ^ 2 = (N : ℝ) * ∑ i : Fin N, w i ^ 2 :=
          (div_eq_one_iff_eq (ne_of_gt hNS2pos)).mp heq
        have hvar0 : (∑ i : Fin N, (w i - weightMean w) ^ 2) = 0 := by
          rw [sum_sq_sub_mean_sq hN w, hmul]
          field_simp [ne_of_gt hNR]
          ring
        have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hvar0
        intro i j
        have hi := sq_eq_zero_iff.mp (heach i (Finset.mem_univ i))
        have hj := sq_eq_zero_iff.mp (heach j (Finset.mem_univ j))
        linarith
      · intro hconst
        let c0 := w i0
        have hw_eq : ∀ i : Fin N, w i = c0 := fun i => hconst i i0
        unfold kishEffectiveFraction
        simp_rw [hw_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hc0_ne : c0 ≠ 0 := ne_of_gt (hw i0)
        field_simp [hc0_ne, ne_of_gt hNR]
    · unfold kishNeffPrintedEq4
      have hnum : (∑ i : Fin N, c * w i) ^ 2 = c ^ 2 * (∑ i : Fin N, w i) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
      have hden : (∑ i : Fin N, (c * w i) ^ 2) = c ^ 2 * (∑ i : Fin N, w i ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 (ne_of_gt hc))]
    · unfold kishEffectiveFraction
      have hnum : (∑ i : Fin N, c * w i) ^ 2 = c ^ 2 * (∑ i : Fin N, w i) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
      have hden : (N : ℝ) * (∑ i : Fin N, (c * w i) ^ 2) =
          c ^ 2 * ((N : ℝ) * (∑ i : Fin N, w i ^ 2)) := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        ring
      rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 (ne_of_gt hc))]
  · intro N delta hN2 hdelta_pos hdelta_lt
    dsimp only
    let w : Fin N → ℝ := fun i => if i.val = 0 then 1 else delta
    have hw_pos : ∀ i : Fin N, 0 < w i := by
      intro i; dsimp only [w]; split_ifs <;> linarith
    have hNpos : 0 < N := by omega
    have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    let i0 : Fin N := ⟨0, hNpos⟩
    have hS2_gt1 : 1 < ∑ i : Fin N, w i ^ 2 := by
      let i1 : Fin N := ⟨1, by omega⟩
      have hne01 : i0 ≠ i1 := by
        intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
      have hpair : w i0 ^ 2 + w i1 ^ 2 ≤ ∑ i : Fin N, w i ^ 2 := by
        have hsub : ({i0, i1} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg (w i))
        rw [Finset.sum_pair hne01] at hs
        exact hs
      have hw0 : w i0 = 1 := by simp [w, i0]
      have hw1 : w i1 = delta := by simp [w, i1]
      rw [hw0, hw1] at hpair
      nlinarith [sq_pos_of_pos hdelta_pos]
    have hS1_lt : ∑ i : Fin N, w i < 21 / 20 := by
      have hsplit : (∑ i : Fin N, w i) = w i0 + ∑ i ∈ Finset.univ.erase i0, w i :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
      have hw0 : w i0 = 1 := by simp [w, i0]
      have herase : ∀ i ∈ Finset.univ.erase i0, w i = delta := by
        intro i hi
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ 0 := by
          intro h0
          apply hne
          ext
          exact h0
        simp [w, hval]
      rw [hsplit, hw0, Finset.sum_congr rfl herase, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      have hcard : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := by
        have : N - 1 < N := by omega
        exact_mod_cast this
      have hprod : ((N - 1 : ℕ) : ℝ) * delta < (N : ℝ) * (1 / (20 * (N : ℝ))) := by
        calc ((N - 1 : ℕ) : ℝ) * delta < (N : ℝ) * delta :=
              mul_lt_mul_of_pos_right hcard hdelta_pos
          _ < (N : ℝ) * (1 / (20 * (N : ℝ))) :=
              mul_lt_mul_of_pos_left hdelta_lt (by linarith)
      have hsimp : (N : ℝ) * (1 / (20 * (N : ℝ))) = 1 / 20 := by
        field_simp [show (N : ℝ) ≠ 0 by linarith]
      linarith
    have hS1_pos : 0 < ∑ i : Fin N, w i :=
      Finset.sum_pos' (fun i _ => le_of_lt (hw_pos i)) ⟨i0, Finset.mem_univ i0, hw_pos i0⟩
    constructor
    · have hge1 : 1 ≤ kishNeffPrintedEq4 w := by
        unfold kishNeffPrintedEq4
        exact (one_le_div (by linarith)).mpr (kish_lower_le w hw_pos)
      linarith
    · unfold kishEffectiveFraction
      have hsq_lt : (∑ i : Fin N, w i) ^ 2 < (21 / 20 : ℝ) ^ 2 := by nlinarith
      have hden_gt : (2 : ℝ) < (N : ℝ) * ∑ i : Fin N, w i ^ 2 := by nlinarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · intro N w hN hw
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let i0 : Fin N := ⟨0, hN⟩
    have hS1pos : 0 < ∑ i : Fin N, w i :=
      Finset.sum_pos' (fun i _ => le_of_lt (hw i)) ⟨i0, Finset.mem_univ i0, hw i0⟩
    have hS2pos : 0 < ∑ i : Fin N, w i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (hw i0)⟩
    have hcv_id : 1 + weightCVSq w = ((N : ℝ) * ∑ i : Fin N, w i ^ 2) / (∑ i : Fin N, w i) ^ 2 := by
      unfold weightCVSq weightVar
      rw [sum_sq_sub_mean_sq hN w]
      unfold weightMean
      field_simp [ne_of_gt hNR, ne_of_gt hS1pos]
      ring
    have hphi_cv : kishEffectiveFraction w = 1 / (1 + weightCVSq w) := by
      rw [hcv_id]
      unfold kishEffectiveFraction
      field_simp [ne_of_gt hNR, ne_of_gt hS1pos, ne_of_gt hS2pos]
    have hcv_nn : 0 ≤ weightCVSq w := by
      unfold weightCVSq weightVar
      exact div_nonneg (div_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _)) (le_of_lt hNR))
        (sq_nonneg _)
    refine ⟨hphi_cv, ?_⟩
    rw [hphi_cv]
    have hden_pos : 0 < 1 + weightCVSq w := by linarith
    constructor
    · intro hlt
      have hmul := (lt_div_iff₀ hden_pos).mp hlt
      linarith
    · intro hlt
      exact (lt_div_iff₀ hden_pos).mpr (by linarith)
  · intro N w hN hw
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let i0 : Fin N := ⟨0, hN⟩
    have hS1pos : 0 < ∑ i : Fin N, w i :=
      Finset.sum_pos' (fun i _ => le_of_lt (hw i)) ⟨i0, Finset.mem_univ i0, hw i0⟩
    have hS2pos : 0 < ∑ i : Fin N, w i ^ 2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (hw i0)⟩
    have hp_pos : ∀ i : Fin N, 0 < normalizedWeights w i := fun i => div_pos (hw i) hS1pos
    have hu_pos : ∀ i : Fin N, 0 < uniformDist N i := fun _ => div_pos one_pos hNR
    have hsum_p : (∑ i : Fin N, normalizedWeights w i) = 1 := by
      unfold normalizedWeights
      rw [← Finset.sum_div, div_self (ne_of_gt hS1pos)]
    have hsum_u : (∑ i : Fin N, uniformDist N i) = 1 := by
      unfold uniformDist
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNR]
    have hkl_nn := klDivergence_nonneg hp_pos hu_pos hsum_p hsum_u
    have hphi_pos : 0 < kishEffectiveFraction w := by
      unfold kishEffectiveFraction
      exact div_pos (sq_pos_of_pos hS1pos) (mul_pos hNR hS2pos)
    set S2 : ℝ := (N : ℝ) * ∑ i : Fin N, (normalizedWeights w i) ^ 2
    have hS2_eq : S2 = 1 / kishEffectiveFraction w := by
      dsimp only [S2]
      unfold normalizedWeights kishEffectiveFraction
      simp_rw [div_pow, ← Finset.sum_div]
      field_simp [ne_of_gt hNR, ne_of_gt hS1pos, ne_of_gt hS2pos]
    have hS2_pos : 0 < S2 := by rw [hS2_eq]; exact div_pos one_pos hphi_pos
    have hlogS2 : Real.log S2 = -Real.log (kishEffectiveFraction w) := by
      rw [hS2_eq, Real.log_div one_ne_zero (ne_of_gt hphi_pos), Real.log_one]
      ring
    have hkl_le : klDivergence (normalizedWeights w) (uniformDist N) ≤
        -Real.log (kishEffectiveFraction w) := by
      rw [← hlogS2]
      have hterm : ∀ i : Fin N,
          normalizedWeights w i * Real.log (normalizedWeights w i / uniformDist N i) -
            normalizedWeights w i * Real.log S2 ≤
          normalizedWeights w i * (((N : ℝ) * normalizedWeights w i) / S2 - 1) := by
        intro i
        have harg : normalizedWeights w i / uniformDist N i = (N : ℝ) * normalizedWeights w i := by
          unfold uniformDist
          field_simp [ne_of_gt hNR]
        rw [harg]
        have hsub : normalizedWeights w i * Real.log ((N : ℝ) * normalizedWeights w i) -
            normalizedWeights w i * Real.log S2 =
            normalizedWeights w i * Real.log (((N : ℝ) * normalizedWeights w i) / S2) := by
          rw [Real.log_div (ne_of_gt (mul_pos hNR (hp_pos i))) (ne_of_gt hS2_pos)]
          ring
        rw [hsub]
        exact mul_le_mul_of_nonneg_left
          (log_le_sub_one (div_pos (mul_pos hNR (hp_pos i)) hS2_pos)) (le_of_lt (hp_pos i))
      have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul] at hsum_le
      have hrhs : (∑ i : Fin N, normalizedWeights w i * (((N : ℝ) * normalizedWeights w i) / S2 - 1)) = 0 := by
        have hrew : ∀ i : Fin N,
            normalizedWeights w i * (((N : ℝ) * normalizedWeights w i) / S2 - 1) =
              ((N : ℝ) / S2) * (normalizedWeights w i) ^ 2 - normalizedWeights w i := by
          intro i; ring
        simp_rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p]
        have hdef : (N : ℝ) * (∑ i : Fin N, (normalizedWeights w i) ^ 2) = S2 := rfl
        have hmul : ((N : ℝ) / S2) * (∑ i : Fin N, (normalizedWeights w i) ^ 2) =
            ((N : ℝ) * (∑ i : Fin N, (normalizedWeights w i) ^ 2)) / S2 := by ring
        rw [hmul, hdef, div_self (ne_of_gt hS2_pos), sub_self]
      unfold klDivergence
      linarith
    refine ⟨hkl_nn, hkl_le, ?_⟩
    intro hgt
    have hlog_lt : Real.log ((6 : ℝ) / 10) < Real.log (kishEffectiveFraction w) :=
      Real.log_lt_log (by norm_num) hgt
    have hlog53 : -Real.log ((6 : ℝ) / 10) = Real.log ((5 : ℝ) / 3) := by
      have h610 : ((6 : ℝ) / 10) = ((5 : ℝ) / 3)⁻¹ := by norm_num
      rw [h610, Real.log_inv]
      ring
    linarith

/-! ## Theorem 5: TTR105–115 Amyloid Aggregation Kinetics & Polymorphic Cross-β Fibril Geometry -/

theorem solution_amyloid_aggregation_kinetics_and_fibril_geometry :
    StatementAmyloidAggregationKineticsAndFibrilGeometry := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k tauHalf t delta hk
    have hhalf : boltzmannSigmoid k tauHalf tauHalf = 1 / 2 := by
      unfold boltzmannSigmoid
      simp only [sub_self, mul_zero, Real.exp_zero]
      norm_num
    have hsym : 1 - boltzmannSigmoid k tauHalf (tauHalf + delta) =
        boltzmannSigmoid k tauHalf (tauHalf - delta) := by
      unfold boltzmannSigmoid
      have h1 : -k * (tauHalf + delta - tauHalf) = -(k * delta) := by ring
      have h2 : -k * (tauHalf - delta - tauHalf) = k * delta := by ring
      rw [h1, h2, Real.exp_neg]
      have he_pos : 0 < Real.exp (k * delta) := Real.exp_pos _
      have he_ne : Real.exp (k * delta) ≠ 0 := ne_of_gt he_pos
      have hden1 : 1 + (Real.exp (k * delta))⁻¹ ≠ 0 := by positivity
      have hden2 : 1 + Real.exp (k * delta) ≠ 0 := by positivity
      field_simp [he_ne, hden1, hden2]
      ring
    have hd1 : ∀ x : ℝ, HasDerivAt (fun y => boltzmannSigmoid k tauHalf y)
        (k * boltzmannSigmoid k tauHalf x * (1 - boltzmannSigmoid k tauHalf x)) x := by
      intro x
      have hlin : HasDerivAt (fun y : ℝ => -k * (y - tauHalf)) (-k) x := by
        simpa using ((hasDerivAt_id x).sub_const tauHalf).const_mul (-k)
      have hexp := hlin.exp
      have hden := hexp.const_add 1
      have hden_ne : 1 + Real.exp (-k * (x - tauHalf)) ≠ 0 := by positivity
      have hdiv := (hasDerivAt_const x (1 : ℝ)).div hden hden_ne
      unfold boltzmannSigmoid
      exact hdiv.congr_deriv (by field_simp [hden_ne]; ring)
    have hd2 : HasDerivAt (fun x => k * boltzmannSigmoid k tauHalf x * (1 - boltzmannSigmoid k tauHalf x))
        (k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) *
          (1 - 2 * boltzmannSigmoid k tauHalf t)) t := by
      have h1 := (hd1 t).const_mul k
      have h2 := (hd1 t).const_sub 1
      exact (h1.mul h2).congr_deriv (by ring)
    have hden_pos : 0 < 1 + Real.exp (-k * (t - tauHalf)) := by positivity
    have hm_pos : 0 < boltzmannSigmoid k tauHalf t := by
      unfold boltzmannSigmoid
      exact div_pos one_pos hden_pos
    have h1mm_pos : 0 < 1 - boltzmannSigmoid k tauHalf t := by
      unfold boltzmannSigmoid
      have h1 : 1 - 1 / (1 + Real.exp (-k * (t - tauHalf))) =
          Real.exp (-k * (t - tauHalf)) / (1 + Real.exp (-k * (t - tauHalf))) := by
        field_simp [ne_of_gt hden_pos]; ring
      rw [h1]
      exact div_pos (Real.exp_pos _) hden_pos
    have hrate_le : k * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) ≤ k / 4 := by
      have hsq : 0 ≤ (boltzmannSigmoid k tauHalf t - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    have h1m2m : 1 - 2 * boltzmannSigmoid k tauHalf t =
        (Real.exp (-k * (t - tauHalf)) - 1) / (1 + Real.exp (-k * (t - tauHalf))) := by
      unfold boltzmannSigmoid
      field_simp [ne_of_gt hden_pos]
      ring
    refine ⟨hhalf, hsym, hd1 t, hd2, hrate_le, ?_, ?_, ?_⟩
    · intro hne
      have hm_ne : boltzmannSigmoid k tauHalf t ≠ 1 / 2 := by
        intro heq
        unfold boltzmannSigmoid at heq
        have hexp1 : Real.exp (-k * (t - tauHalf)) = 1 := by
          have := (div_eq_iff (ne_of_gt hden_pos)).mp heq
          linarith
        have harg0 : -k * (t - tauHalf) = 0 := by
          have := congrArg Real.log hexp1
          simpa using this
        have hdiff0 : t - tauHalf = 0 := by nlinarith
        exact hne (by linarith)
      have hsq_pos : 0 < (boltzmannSigmoid k tauHalf t - 1 / 2) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr hm_ne)
      nlinarith
    · intro hlt
      have hexp_gt1 : 1 < Real.exp (-k * (t - tauHalf)) := Real.one_lt_exp_iff.mpr (by nlinarith)
      have hpos : 0 < 1 - 2 * boltzmannSigmoid k tauHalf t := by
        rw [h1m2m]
        exact div_pos (by linarith) hden_pos
      have hk2 : 0 < k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) := by
        positivity
      exact mul_pos hk2 hpos
    · intro hgt
      have hexp_lt1 : Real.exp (-k * (t - tauHalf)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hneg : 1 - 2 * boltzmannSigmoid k tauHalf t < 0 := by
        rw [h1m2m]
        exact div_neg_of_neg_of_pos (by linarith) hden_pos
      have hk2 : 0 < k ^ 2 * boltzmannSigmoid k tauHalf t * (1 - boltzmannSigmoid k tauHalf t) := by
        positivity
      exact mul_neg_of_pos_of_neg hk2 hneg
  · intro k tauHalf tauSeed hk
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hlag_val : boltzmannSigmoid k tauHalf (sigmoidalLagTime k tauHalf) = 1 / (1 + Real.exp 2) := by
      unfold boltzmannSigmoid sigmoidalLagTime
      have harg : -k * (tauHalf - 2 / k - tauHalf) = 2 := by
        field_simp [hk_ne]
        ring
      rw [harg]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have he_lo := Real.exp_one_gt_d9
    have he_hi := Real.exp_one_lt_d9
    have he2_lo : (7.389 : ℝ) < Real.exp 2 := by rw [he2]; nlinarith
    have he2_hi : Real.exp 2 < (7.390 : ℝ) := by rw [he2]; nlinarith
    have hden_pos : 0 < 1 + Real.exp 2 := by linarith
    refine ⟨?_, hlag_val, ?_, ?_, ?_⟩
    · unfold sigmoidalLagTime
      field_simp [hk_ne]
      ring
    · rw [hlag_val, lt_div_iff₀ hden_pos]
      nlinarith
    · rw [hlag_val, div_lt_iff₀ hden_pos]
      nlinarith
    · unfold sigmoidalLagTime
      ring
  · intro A KM n2 u _ hKM hn2
    have hKM_ne : KM ≠ 0 := ne_of_gt hKM
    have hx_pos : 0 < Real.exp (n2 * u) / KM := div_pos (Real.exp_pos _) hKM
    have hden_pos : 0 < 1 + Real.exp (n2 * u) / KM := by linarith
    have hden_ne : 1 + Real.exp (n2 * u) / KM ≠ 0 := ne_of_gt hden_pos
    have hd_exp : HasDerivAt (fun x : ℝ => Real.exp (n2 * x) / KM)
        (n2 * Real.exp (n2 * u) / KM) u := by
      have hlin : HasDerivAt (fun x : ℝ => n2 * x) n2 u := by
        simpa using (hasDerivAt_id u).const_mul n2
      exact (hlin.exp.div_const KM).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun x : ℝ => Real.log (1 + Real.exp (n2 * x) / KM))
        ((n2 * Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM)) u := by
      exact (hd_exp.const_add 1).log hden_ne
    have hd1 : HasDerivAt (fun x => logHalfTimeSaturatedSecNuc A KM n2 x)
        (scalingExponentSaturatedSecNuc KM n2 u) u := by
      have hlin : HasDerivAt (fun x : ℝ => Real.log A - ((n2 + 1) / 2) * x)
          (-((n2 + 1) / 2)) u := by
        simpa using ((hasDerivAt_id u).const_mul ((n2 + 1) / 2)).const_sub (Real.log A)
      have h := hlin.add (hd_log.const_mul (1 / 2 : ℝ))
      unfold logHalfTimeSaturatedSecNuc scalingExponentSaturatedSecNuc
      exact h.congr_deriv (by field_simp [hden_ne, hKM_ne]; ring)
    have hd2 : HasDerivAt (fun x => scalingExponentSaturatedSecNuc KM n2 x)
        ((n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2) u := by
      have hden2 : HasDerivAt (fun x : ℝ => 2 * (1 + Real.exp (n2 * x) / KM))
          (2 * (n2 * Real.exp (n2 * u) / KM)) u :=
        (hd_exp.const_add 1).const_mul 2
      have hden2_ne : 2 * (1 + Real.exp (n2 * u) / KM) ≠ 0 := mul_ne_zero (by norm_num) hden_ne
      have hdiv := (hasDerivAt_const u n2).div hden2 hden2_ne
      have hsub := hdiv.const_sub (-(1 / 2 : ℝ))
      unfold scalingExponentSaturatedSecNuc
      exact hsub.congr_deriv (by field_simp [hden_ne, hKM_ne]; ring)
    have hcurv_pos : 0 < (n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2 := by
      positivity
    have hcurv_le : (n2 ^ 2 / 2) * (Real.exp (n2 * u) / KM) / (1 + Real.exp (n2 * u) / KM) ^ 2 ≤
        n2 ^ 2 / 8 := by
      rw [div_le_iff₀ (pow_pos hden_pos 2)]
      have hsq : 0 ≤ (1 - Real.exp (n2 * u) / KM) ^ 2 := sq_nonneg _
      have hn2sq : 0 ≤ n2 ^ 2 := sq_nonneg _
      nlinarith
    have hgt_lo : -((n2 + 1) / 2) < scalingExponentSaturatedSecNuc KM n2 u := by
      unfold scalingExponentSaturatedSecNuc
      have hfrac : n2 / (2 * (1 + Real.exp (n2 * u) / KM)) < n2 / 2 := by
        exact div_lt_div_of_pos_left hn2 (by norm_num) (by linarith)
      linarith
    have hlt_hi : scalingExponentSaturatedSecNuc KM n2 u < -(1 / 2 : ℝ) := by
      unfold scalingExponentSaturatedSecNuc
      have hpos : 0 < n2 / (2 * (1 + Real.exp (n2 * u) / KM)) := by positivity
      linarith
    have hmid : scalingExponentSaturatedSecNuc KM n2 (Real.log KM / n2) = -((n2 + 2) / 4) := by
      unfold scalingExponentSaturatedSecNuc
      have harg : n2 * (Real.log KM / n2) = Real.log KM := by field_simp [ne_of_gt hn2]
      rw [harg, Real.exp_log hKM, div_self hKM_ne]
      ring
    exact ⟨hd1, hd2, hcurv_pos, hcurv_le, hgt_lo, hlt_hi, hmid⟩
  · intro KM n2 u gamma0 hKM hn2 hle
    have hx_pos : 0 < Real.exp (n2 * u) / KM := div_pos (Real.exp_pos _) hKM
    have hgt_lo : -((n2 + 1) / 2) < scalingExponentSaturatedSecNuc KM n2 u := by
      unfold scalingExponentSaturatedSecNuc
      have hfrac : n2 / (2 * (1 + Real.exp (n2 * u) / KM)) < n2 / 2 :=
        div_lt_div_of_pos_left hn2 (by norm_num) (by linarith)
      linarith
    linarith
  · intro a1 a2 dBeta hd ha1 hlt
    unfold fibrilCrossoverDist
    have hdiv : 180 / |a2| < 180 / |a1| := div_lt_div_of_pos_left (by norm_num) ha1 hlt
    exact mul_lt_mul_of_pos_right hdiv hd
  · unfold fibrilCrossoverDist
    norm_num
  · intro Ntot dBeta Scross Nfib1 Nfib2 hNtot hd hS h1 hlt
    exact div_lt_div_of_pos_left (mul_pos hNtot hd) (mul_pos h1 hS)
      (mul_lt_mul_of_pos_right hlt hS)

end BioProblems.MultiEgoAmyloidAggregationKinetics
