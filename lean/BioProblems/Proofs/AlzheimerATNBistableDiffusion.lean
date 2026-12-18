import BioProblems.Statements.AlzheimerATNBistableDiffusion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formal Proofs for Uncovering System Vulnerability and Criticality in Alzheimer's Disease (AT[N] Bistable Reaction-Diffusion)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
4 verbatim-verified mathematical errata (audited directly against rendered PDF pages
`page-06.png`--`page-12.png` and `paper_clean.txt` of arXiv:2201.08941) for:

Jingwen Zhang, Qing Liu, Haorui Zhang, Michelle Dai, Qianqian Song, Defu Yang, Guorong Wu &
Minghan Chen (2022), *Uncovering the system vulnerability and criticality of human brain under
dynamical neuropathological events in Alzheimer's disease*, arXiv:2201.08941.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlzheimerATNBistableDiffusion

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical Helpers for Hill Kinetics & AT[N] Feedback -/

private lemma hillFunc_nonneg (n : ℕ) {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    0 ≤ hillFunc n K x := by
  unfold hillFunc
  positivity

private lemma hillFunc_pos (n : ℕ) {K x : ℝ} (hK : 0 < K) (hx : 0 < x) :
    0 < hillFunc n K x := by
  unfold hillFunc
  positivity

private lemma hillFunc_lt_one (n : ℕ) {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    hillFunc n K x < 1 := by
  unfold hillFunc
  have hKn : 0 < K ^ n := pow_pos hK n
  have hxn : 0 ≤ x ^ n := pow_nonneg hx n
  rw [div_lt_one (by linarith)]
  linarith

private lemma hillFunc_strictMono {n : ℕ} (hn : 1 ≤ n) {K x1 x2 : ℝ}
    (hK : 0 < K) (hx1 : 0 ≤ x1) (hlt : x1 < x2) :
    hillFunc n K x1 < hillFunc n K x2 := by
  unfold hillFunc
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hKn : 0 < K ^ n := pow_pos hK n
  have hx1n : 0 ≤ x1 ^ n := pow_nonneg hx1 n
  have hx2 : 0 ≤ x2 := le_trans hx1 (le_of_lt hlt)
  have hpow : x1 ^ n < x2 ^ n := pow_lt_pow_left₀ hlt hx1 hn0
  have hd1 : 0 < K ^ n + x1 ^ n := by linarith
  have hd2 : 0 < K ^ n + x2 ^ n := by
    have : 0 ≤ x2 ^ n := pow_nonneg hx2 n
    linarith
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

private lemma hillFunc_strictAnti_K {n : ℕ} (hn : 1 ≤ n) {K1 K2 x : ℝ}
    (hK1 : 0 < K1) (hKlt : K1 < K2) (hx : 0 < x) :
    hillFunc n K2 x < hillFunc n K1 x := by
  unfold hillFunc
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hxn : 0 < x ^ n := pow_pos hx n
  have hKpow : K1 ^ n < K2 ^ n := pow_lt_pow_left₀ hKlt (le_of_lt hK1) hn0
  have hd1 : 0 < K1 ^ n + x ^ n := by
    have : 0 < K1 ^ n := pow_pos hK1 n
    linarith
  exact div_lt_div_of_pos_left hxn hd1 (by linarith)

private lemma hasDerivAt_hillFunc {n : ℕ} (hn : 1 ≤ n) {K x : ℝ}
    (hK : 0 < K) (hx : 0 ≤ x) :
    HasDerivAt (hillFunc n K) (hillDeriv n K x) x := by
  have hnum : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x :=
    hasDerivAt_pow n x
  have hden : HasDerivAt (fun t : ℝ => K ^ n + t ^ n) (0 + (n : ℝ) * x ^ (n - 1)) x :=
    (hasDerivAt_const x (K ^ n)).add hnum
  have hden_ne : K ^ n + x ^ n ≠ 0 := by
    have hKn : 0 < K ^ n := pow_pos hK n
    have hxn : 0 ≤ x ^ n := pow_nonneg hx n
    linarith
  have hdiv := hnum.div hden hden_ne
  refine hdiv.congr_deriv ?_
  unfold hillDeriv
  have hpow : x ^ (n - 1) * x = x ^ n := by
    cases n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
  ring

private lemma hillDeriv_nonneg (n : ℕ) {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    0 ≤ hillDeriv n K x := by
  unfold hillDeriv
  positivity

private lemma hillDeriv_le_coarse {n : ℕ} (hn : 1 ≤ n) {K x : ℝ}
    (hK : 0 < K) (hx : 0 ≤ x) :
    hillDeriv n K x ≤ (n : ℝ) / K := by
  unfold hillDeriv
  have hKn : 0 < K ^ n := pow_pos hK n
  have hxn : 0 ≤ x ^ n := pow_nonneg hx n
  have hden : 0 < (K ^ n + x ^ n) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden hK]
  have hcore : K ^ n * x ^ (n - 1) * K ≤ (K ^ n + x ^ n) ^ 2 := by
    rcases le_total x K with hle | hge
    · have h1 : x ^ (n - 1) ≤ K ^ (n - 1) := pow_le_pow_left₀ hx hle (n - 1)
      have h2 : K ^ (n - 1) * K = K ^ n := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]
      have h3 : K ^ n * x ^ (n - 1) * K ≤ K ^ n * K ^ n := by
        calc
          K ^ n * x ^ (n - 1) * K = K ^ n * (x ^ (n - 1) * K) := by ring
          _ ≤ K ^ n * (K ^ (n - 1) * K) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (le_of_lt hK)) (le_of_lt hKn)
          _ = K ^ n * K ^ n := by rw [h2]
      nlinarith
    · have h1 : K * x ^ (n - 1) ≤ x ^ n := by
        have h2 : x * x ^ (n - 1) = x ^ n := by
          cases n with
          | zero => omega
          | succ m => simp [pow_succ, mul_comm]
        have hxpow : 0 ≤ x ^ (n - 1) := pow_nonneg hx (n - 1)
        nlinarith
      have h3 : K ^ n * x ^ (n - 1) * K ≤ K ^ n * x ^ n := by
        calc
          K ^ n * x ^ (n - 1) * K = K ^ n * (K * x ^ (n - 1)) := by ring
          _ ≤ K ^ n * x ^ n := mul_le_mul_of_nonneg_left h1 (le_of_lt hKn)
      nlinarith
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc
    (n : ℝ) * K ^ n * x ^ (n - 1) * K = (n : ℝ) * (K ^ n * x ^ (n - 1) * K) := by ring
    _ ≤ (n : ℝ) * (K ^ n + x ^ n) ^ 2 := mul_le_mul_of_nonneg_left hcore hn_nonneg

private lemma hillDeriv_two_le_sharp {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x) :
    hillDeriv 2 K x ≤ hillMaxSlope2 K := by
  have h1 : 0 ≤ hillDeriv 2 K x := hillDeriv_nonneg 2 hK hx
  have h2 : 0 ≤ hillMaxSlope2 K := by
    unfold hillMaxSlope2
    have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    positivity
  rw [← sq_le_sq₀ h1 h2]
  unfold hillDeriv hillMaxSlope2
  have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden1 : 0 < ((K ^ 2 + x ^ 2) ^ 2) ^ 2 := by positivity
  have hden2 : 0 < (8 * K) ^ 2 := by positivity
  have hnum_sq : (3 * Real.sqrt 3) ^ 2 = 27 := by nlinarith
  rw [div_pow, div_pow, hnum_sq, div_le_div_iff₀ hden1 hden2]
  have hpoly :
      27 * ((K ^ 2 + x ^ 2) ^ 2) ^ 2 - ((2 : ℝ) * K ^ 2 * x ^ (2 - 1)) ^ 2 * (8 * K) ^ 2 =
        (3 * x ^ 2 - K ^ 2) ^ 2 * (27 * K ^ 4 + 14 * K ^ 2 * x ^ 2 + 3 * x ^ 4) := by
    norm_num
    ring
  have hnonneg :
      0 ≤ (3 * x ^ 2 - K ^ 2) ^ 2 * (27 * K ^ 4 + 14 * K ^ 2 * x ^ 2 + 3 * x ^ 4) := by
    positivity
  push_cast
  linarith

private lemma hillDeriv_two_lt_sharp {K x : ℝ} (hK : 0 < K) (hx : 0 ≤ x)
    (hne : x ≠ hillInflection2 K) :
    hillDeriv 2 K x < hillMaxSlope2 K := by
  have h1 : 0 ≤ hillDeriv 2 K x := hillDeriv_nonneg 2 hK hx
  have h2 : 0 ≤ hillMaxSlope2 K := by
    unfold hillMaxSlope2
    have hsq : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    positivity
  rw [← sq_lt_sq₀ h1 h2]
  unfold hillDeriv hillMaxSlope2
  have hsqrt3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hden1 : 0 < ((K ^ 2 + x ^ 2) ^ 2) ^ 2 := by positivity
  have hden2 : 0 < (8 * K) ^ 2 := by positivity
  have hnum_sq : (3 * Real.sqrt 3) ^ 2 = 27 := by nlinarith
  rw [div_pow, div_pow, hnum_sq, div_lt_div_iff₀ hden1 hden2]
  have hpoly :
      27 * ((K ^ 2 + x ^ 2) ^ 2) ^ 2 - ((2 : ℝ) * K ^ 2 * x ^ (2 - 1)) ^ 2 * (8 * K) ^ 2 =
        (3 * x ^ 2 - K ^ 2) ^ 2 * (27 * K ^ 4 + 14 * K ^ 2 * x ^ 2 + 3 * x ^ 4) := by
    norm_num
    ring
  have hne_sq : 3 * x ^ 2 - K ^ 2 ≠ 0 := by
    intro h0
    apply hne
    unfold hillInflection2
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq_eq : (Real.sqrt 3 * x) ^ 2 = K ^ 2 := by nlinarith
    have hlin : Real.sqrt 3 * x = K := by
      have h1' : 0 ≤ Real.sqrt 3 * x := by positivity
      have h2' : 0 ≤ K := le_of_lt hK
      nlinarith
    field_simp [ne_of_gt hs3_pos]
    linarith
  have hpos1 : 0 < (3 * x ^ 2 - K ^ 2) ^ 2 := sq_pos_of_ne_zero hne_sq
  have hpos2 : 0 < 27 * K ^ 4 + 14 * K ^ 2 * x ^ 2 + 3 * x ^ 4 := by positivity
  have hpos := mul_pos hpos1 hpos2
  push_cast
  linarith

private lemma hillDeriv_two_mono_le {K x1 x2 : ℝ} (hK : 0 < K)
    (hx1 : 0 ≤ x1) (hle : x1 ≤ x2) (hbound : 3 * x2 ^ 2 ≤ K ^ 2) :
    hillDeriv 2 K x1 ≤ hillDeriv 2 K x2 := by
  unfold hillDeriv
  have hd1 : 0 < (K ^ 2 + x1 ^ 2) ^ 2 := by positivity
  have hd2 : 0 < (K ^ 2 + x2 ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff :
      ((2 : ℝ) * K ^ 2 * x2 ^ (2 - 1)) * (K ^ 2 + x1 ^ 2) ^ 2 -
        ((2 : ℝ) * K ^ 2 * x1 ^ (2 - 1)) * (K ^ 2 + x2 ^ 2) ^ 2 =
        2 * K ^ 2 * (x2 - x1) *
          (K ^ 4 - x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2)) := by
    norm_num
    ring
  have hx2 : 0 ≤ x2 := le_trans hx1 hle
  have h1 : x1 * x2 ≤ x2 ^ 2 := by nlinarith
  have h2 : 2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2 ≤ 3 * K ^ 2 := by nlinarith
  have h3 : 0 ≤ 2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2 := by positivity
  have h4 : x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) ≤ x2 ^ 2 * (3 * K ^ 2) := by
    nlinarith
  have hbr : 0 ≤ K ^ 4 - x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) := by nlinarith
  have hfac : 0 ≤ 2 * K ^ 2 * (x2 - x1) *
      (K ^ 4 - x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2)) := by
    have : 0 ≤ x2 - x1 := sub_nonneg.mpr hle
    positivity
  push_cast
  linarith

private lemma hillDeriv_two_anti_ge {K x1 x2 : ℝ} (hK : 0 < K)
    (hx1 : 0 ≤ x1) (hle : x1 ≤ x2) (hbound : K ^ 2 ≤ 3 * x1 ^ 2) :
    hillDeriv 2 K x2 ≤ hillDeriv 2 K x1 := by
  unfold hillDeriv
  have hd1 : 0 < (K ^ 2 + x1 ^ 2) ^ 2 := by positivity
  have hd2 : 0 < (K ^ 2 + x2 ^ 2) ^ 2 := by positivity
  rw [div_le_div_iff₀ hd2 hd1]
  have hdiff :
      ((2 : ℝ) * K ^ 2 * x1 ^ (2 - 1)) * (K ^ 2 + x2 ^ 2) ^ 2 -
        ((2 : ℝ) * K ^ 2 * x2 ^ (2 - 1)) * (K ^ 2 + x1 ^ 2) ^ 2 =
        2 * K ^ 2 * (x2 - x1) *
          (x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) - K ^ 4) := by
    norm_num
    ring
  have hx2 : 0 ≤ x2 := le_trans hx1 hle
  have h1 : x1 ^ 2 ≤ x1 * x2 := by nlinarith
  have h2 : 3 * K ^ 2 ≤ 2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2 := by nlinarith
  have h4 : x1 ^ 2 * (3 * K ^ 2) ≤ x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) := by
    nlinarith
  have hbr : 0 ≤ x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) - K ^ 4 := by nlinarith
  have hfac : 0 ≤ 2 * K ^ 2 * (x2 - x1) *
      (x1 * x2 * (2 * K ^ 2 + x1 ^ 2 + x1 * x2 + x2 ^ 2) - K ^ 4) := by
    have : 0 ≤ x2 - x1 := sub_nonneg.mpr hle
    positivity
  push_cast
  linarith

private lemma hillDeriv_le_sharp_general {n : ℕ} (hn : 2 ≤ n) {K x : ℝ}
    (hK : 0 < K) (hx : 0 ≤ x) :
    hillDeriv n K x ≤ hillMaxSlopeReal n K := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set p : ℝ := ((n : ℝ) + 1) / (2 * (n : ℝ))
  set q : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ))
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hq_pos : 0 < q := by
    dsimp [q]
    exact div_pos (by linarith) (by positivity)
  have hpq : p + q = 1 := by
    dsimp [p, q]
    field_simp [ne_of_gt hn_pos]
    ring
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hsub_ne : n - 1 ≠ 0 := by omega
    have h0 : hillDeriv n K 0 = 0 := by
      unfold hillDeriv
      rw [zero_pow hsub_ne]
      simp
    rw [h0]
    unfold hillMaxSlopeReal
    have hp1 : 0 ≤ ((n : ℝ) + 1) / (2 * (n : ℝ)) := le_of_lt hp_pos
    have hq1 : 0 ≤ ((n : ℝ) - 1) / (2 * (n : ℝ)) := le_of_lt hq_pos
    have hpow1 : 0 ≤ (((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (((n : ℝ) + 1) / (n : ℝ)) :=
      Real.rpow_nonneg hp1 _
    have hpow2 : 0 ≤ (((n : ℝ) - 1) / (2 * (n : ℝ))) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
      Real.rpow_nonneg hq1 _
    positivity
  · set s : ℝ := x / K
    have hs_pos : 0 < s := div_pos hx_pos hK
    have hsn_pos : 0 < s ^ n := pow_pos hs_pos n
    have ham :=
      Real.geom_mean_le_arith_mean2_weighted (le_of_lt hp_pos) (le_of_lt hq_pos)
        (le_of_lt (inv_pos.mpr hp_pos)) (le_of_lt (div_pos hsn_pos hq_pos)) hpq
    have hrhs : p * p⁻¹ + q * (s ^ n / q) = 1 + s ^ n := by
      field_simp [ne_of_gt hp_pos, ne_of_gt hq_pos]
    rw [hrhs] at ham
    have hlhs_nonneg : 0 ≤ (p⁻¹) ^ p * (s ^ n / q) ^ q := by positivity
    have hsq : ((p⁻¹) ^ p * (s ^ n / q) ^ q) ^ 2 ≤ (1 + s ^ n) ^ 2 :=
      pow_le_pow_left₀ hlhs_nonneg ham 2
    have hexp_p : ((p⁻¹) ^ p) ^ 2 = (p ^ (2 * p))⁻¹ := by
      rw [← Real.rpow_natCast ((p⁻¹) ^ p) 2, ← Real.rpow_mul (le_of_lt (inv_pos.mpr hp_pos)),
        Real.inv_rpow (le_of_lt hp_pos)]
      congr 1; ring
    have hexp_q : ((s ^ n / q) ^ q) ^ 2 = s ^ (n - 1) * (q ^ (2 * q))⁻¹ := by
      rw [← Real.rpow_natCast ((s ^ n / q) ^ q) 2,
        ← Real.rpow_mul (le_of_lt (div_pos hsn_pos hq_pos)),
        Real.div_rpow (le_of_lt hsn_pos) (le_of_lt hq_pos), div_eq_mul_inv]
      have h1 : (s ^ n) ^ (q * (2 : ℕ)) = s ^ (n - 1) := by
        rw [← Real.rpow_natCast s n, ← Real.rpow_mul (le_of_lt hs_pos)]
        have hq2 : (n : ℝ) * (q * (2 : ℕ)) = ((n - 1 : ℕ) : ℝ) := by
          dsimp [q]
          rw [Nat.cast_sub (show 1 ≤ n by omega)]
          push_cast
          field_simp [ne_of_gt hn_pos]
        rw [hq2, Real.rpow_natCast]
      have h2 : q * (2 : ℕ) = 2 * q := by push_cast; ring
      rw [h1, h2]
    have hprod_sq :
        ((p⁻¹) ^ p * (s ^ n / q) ^ q) ^ 2 = s ^ (n - 1) * (p ^ (2 * p))⁻¹ * (q ^ (2 * q))⁻¹ := by
      rw [mul_pow, hexp_p, hexp_q]; ring
    rw [hprod_sq] at hsq
    have hp2p_pos : 0 < p ^ (2 * p) := Real.rpow_pos_of_pos hp_pos _
    have hq2q_pos : 0 < q ^ (2 * q) := Real.rpow_pos_of_pos hq_pos _
    have hs_bound : s ^ (n - 1) / (1 + s ^ n) ^ 2 ≤ p ^ (2 * p) * q ^ (2 * q) := by
      have hd : 0 < (1 + s ^ n) ^ 2 := by positivity
      rw [div_le_iff₀ hd]
      have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (mul_pos hp2p_pos hq2q_pos))
      have hcancel :
          s ^ (n - 1) * (p ^ (2 * p))⁻¹ * (q ^ (2 * q))⁻¹ * (p ^ (2 * p) * q ^ (2 * q)) =
            s ^ (n - 1) := by
        field_simp [ne_of_gt hp2p_pos, ne_of_gt hq2q_pos]
      nlinarith
    have hrewrite : hillDeriv n K x = ((n : ℝ) / K) * (s ^ (n - 1) / (1 + s ^ n) ^ 2) := by
      unfold hillDeriv
      dsimp [s]
      have hK_ne : K ≠ 0 := ne_of_gt hK
      have hKn_ne : K ^ n ≠ 0 := pow_ne_zero n hK_ne
      have hd1 : K ^ n + x ^ n ≠ 0 := by positivity
      have hd2 : 1 + (x / K) ^ n ≠ 0 := by positivity
      have hKn_mul : K ^ n * (1 + (x / K) ^ n) = K ^ n + x ^ n := by
        rw [div_pow]; field_simp [hKn_ne]
      have hKpow : K ^ (n - 1) * K = K ^ n := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]
      simp_rw [div_pow]
      have hden_eq : (1 + x ^ n / K ^ n) ^ 2 = (K ^ n + x ^ n) ^ 2 / (K ^ n) ^ 2 := by
        field_simp [hKn_ne]
      rw [hden_eq]
      field_simp [hK_ne, hKn_ne, hd1]
      rw [mul_comm, hKpow]
    rw [hrewrite]
    have h2p : 2 * p = ((n : ℝ) + 1) / (n : ℝ) := by
      dsimp [p]; field_simp [ne_of_gt hn_pos]
    have h2q : 2 * q = ((n : ℝ) - 1) / (n : ℝ) := by
      dsimp [q]; field_simp [ne_of_gt hn_pos]
    unfold hillMaxSlopeReal
    rw [← h2p, ← h2q]
    have hmul := mul_le_mul_of_nonneg_left hs_bound (le_of_lt (div_pos hn_pos hK))
    linarith

private lemma hillFunc_lipschitz_of_deriv_bound {n : ℕ} (hn : 1 ≤ n) {K L : ℝ}
    (hK : 0 < K) (hbound : ∀ x : ℝ, 0 ≤ x → hillDeriv n K x ≤ L)
    {x1 x2 : ℝ} (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) :
    |hillFunc n K x1 - hillFunc n K x2| ≤ L * |x1 - x2| := by
  rcases lt_trichotomy x1 x2 with hlt | rfl | hgt
  · have hcont : ContinuousOn (hillFunc n K) (Set.Icc x1 x2) := fun y hy =>
      (hasDerivAt_hillFunc hn hK (le_trans hx1 hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo x1 x2, HasDerivAt (hillFunc n K) (hillDeriv n K y) y :=
      fun y hy => hasDerivAt_hillFunc hn hK (le_trans hx1 (le_of_lt hy.1))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (hillFunc n K) (hillDeriv n K) hlt hcont hdiff
    have hc_nonneg : 0 ≤ c := le_trans hx1 (le_of_lt hc.1)
    have hsub : hillFunc n K x2 - hillFunc n K x1 = hillDeriv n K c * (x2 - x1) := by
      have hne : x2 - x1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hslope
      linarith
    have hsub_pos : 0 < x2 - x1 := sub_pos.mpr hlt
    have hd_nonneg : 0 ≤ hillDeriv n K c := hillDeriv_nonneg n hK hc_nonneg
    rw [abs_sub_comm (hillFunc n K x1), abs_sub_comm x1 x2, hsub,
      abs_of_nonneg (mul_nonneg hd_nonneg (le_of_lt hsub_pos)), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (hbound c hc_nonneg) (le_of_lt hsub_pos)
  · simp
  · have hcont : ContinuousOn (hillFunc n K) (Set.Icc x2 x1) := fun y hy =>
      (hasDerivAt_hillFunc hn hK (le_trans hx2 hy.1)).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo x2 x1, HasDerivAt (hillFunc n K) (hillDeriv n K y) y :=
      fun y hy => hasDerivAt_hillFunc hn hK (le_trans hx2 (le_of_lt hy.1))
    obtain ⟨c, hc, hslope⟩ :=
      exists_hasDerivAt_eq_slope (hillFunc n K) (hillDeriv n K) hgt hcont hdiff
    have hc_nonneg : 0 ≤ c := le_trans hx2 (le_of_lt hc.1)
    have hsub : hillFunc n K x1 - hillFunc n K x2 = hillDeriv n K c * (x1 - x2) := by
      have hne : x1 - x2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      field_simp [hne] at hslope
      linarith
    have hsub_pos : 0 < x1 - x2 := sub_pos.mpr hgt
    have hd_nonneg : 0 ≤ hillDeriv n K c := hillDeriv_nonneg n hK hc_nonneg
    rw [hsub, abs_of_nonneg (mul_nonneg hd_nonneg (le_of_lt hsub_pos)), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (hbound c hc_nonneg) (le_of_lt hsub_pos)

private lemma phiT_pos (p : ATNParams) {A : ℝ} (hA : 0 ≤ A) : 0 < phiT p A := by
  unfold phiT
  have h1 := p.kpT_pos
  have h2 := p.kdT_pos
  have h3 := p.kAT_pos
  have h4 := hillFunc_nonneg p.beta p.KMA_pos hA
  positivity

private lemma phiN_pos (p : ATNParams) {T : ℝ} (hT : 0 < T) : 0 < phiN p T := by
  unfold phiN
  have h1 := p.kTN_pos
  have h2 := p.kr_pos
  have h3 := p.r_pos
  have h4 := hillFunc_pos p.gamma p.KMT_pos hT
  positivity

private lemma phiA_bounds (p : ATNParams) {N : ℝ} (hN : 0 < N) :
    boxAmin p < phiA p N ∧ phiA p N < boxAmax p := by
  unfold boxAmin boxAmax phiA
  have hH0 := hillFunc_pos p.alpha p.KMN_pos hN
  have hH1 := hillFunc_lt_one p.alpha p.KMN_pos (le_of_lt hN)
  have hkNA := p.kNA_pos
  have hkdA := p.kdA_pos
  constructor
  · exact div_lt_div_of_pos_right (by nlinarith) hkdA
  · exact div_lt_div_of_pos_right (by nlinarith) hkdA

private lemma phiT_strictMono (p : ATNParams) {A1 A2 : ℝ} (hA1 : 0 ≤ A1) (hlt : A1 < A2) :
    phiT p A1 < phiT p A2 := by
  unfold phiT
  have hH := hillFunc_strictMono p.beta_ge_one p.KMA_pos hA1 hlt
  have hk := p.kAT_pos
  exact div_lt_div_of_pos_right (by nlinarith) p.kdT_pos

private lemma phiN_strictMono (p : ATNParams) {T1 T2 : ℝ} (hT1 : 0 ≤ T1) (hlt : T1 < T2) :
    phiN p T1 < phiN p T2 := by
  unfold phiN
  have hH := hillFunc_strictMono p.gamma_ge_one p.KMT_pos hT1 hlt
  have hk := p.kTN_pos
  have hd : 0 < p.kr * p.r := mul_pos p.kr_pos p.r_pos
  exact div_lt_div_of_pos_right (by nlinarith) hd

private lemma phiA_strictMono (p : ATNParams) {N1 N2 : ℝ} (hN1 : 0 ≤ N1) (hlt : N1 < N2) :
    phiA p N1 < phiA p N2 := by
  unfold phiA
  have hH := hillFunc_strictMono p.alpha_ge_one p.KMN_pos hN1 hlt
  have hk := p.kNA_pos
  exact div_lt_div_of_pos_right (by nlinarith) p.kdA_pos

private lemma psiMap_strictMono (p : ATNParams) {A1 A2 : ℝ} (hA1 : 0 ≤ A1) (hlt : A1 < A2) :
    psiMap p A1 < psiMap p A2 := by
  unfold psiMap
  have hT1 : 0 < phiT p A1 := phiT_pos p hA1
  have hTlt : phiT p A1 < phiT p A2 := phiT_strictMono p hA1 hlt
  have hN1 : 0 < phiN p (phiT p A1) := phiN_pos p hT1
  have hNlt : phiN p (phiT p A1) < phiN p (phiT p A2) :=
    phiN_strictMono p (le_of_lt hT1) hTlt
  exact phiA_strictMono p (le_of_lt hN1) hNlt

private lemma hasDerivAt_psiMap (p : ATNParams) {A : ℝ} (hA : 0 ≤ A) :
    HasDerivAt (psiMap p) (psiDeriv p A) A := by
  have hT_nonneg : 0 ≤ phiT p A := le_of_lt (phiT_pos p hA)
  have hN_nonneg : 0 ≤ phiN p (phiT p A) := le_of_lt (phiN_pos p (phiT_pos p hA))
  have hdT : HasDerivAt (phiT p) (p.kAT * hillDeriv p.beta p.KMA A / p.kdT) A := by
    have h1 := (hasDerivAt_hillFunc p.beta_ge_one p.KMA_pos hA).const_mul p.kAT
    have h2 := (hasDerivAt_const A p.kpT).add h1
    have h3 := h2.div_const p.kdT
    refine h3.congr_deriv ?_
    ring
  have hdN : HasDerivAt (phiN p) (p.kTN * hillDeriv p.gamma p.KMT (phiT p A) / (p.kr * p.r))
      (phiT p A) := by
    have h1 := (hasDerivAt_hillFunc p.gamma_ge_one p.KMT_pos hT_nonneg).const_mul p.kTN
    have h2 := h1.div_const (p.kr * p.r)
    exact h2
  have hdA : HasDerivAt (phiA p) (p.kNA * hillDeriv p.alpha p.KMN (phiN p (phiT p A)) / p.kdA)
      (phiN p (phiT p A)) := by
    have h1 := (hasDerivAt_hillFunc p.alpha_ge_one p.KMN_pos hN_nonneg).const_mul p.kNA
    have h2 := (hasDerivAt_const (phiN p (phiT p A)) p.kpA).add h1
    have h3 := h2.div_const p.kdA
    refine h3.congr_deriv ?_
    ring
  have hcomp := hdA.comp A (hdN.comp A hdT)
  refine hcomp.congr_deriv ?_
  unfold psiDeriv
  ring

private lemma psiMap_continuousOn_nonneg (p : ATNParams) :
    ContinuousOn (psiMap p) (Set.Ici 0) := fun _A hA =>
  (hasDerivAt_psiMap p hA).continuousAt.continuousWithinAt

private lemma psiMap_lipschitz_of_bounds (p : ATNParams) {LA LT LN : ℝ}
    (hLA : 0 ≤ LA) (hLT : 0 ≤ LT) (hLN : 0 ≤ LN)
    (hbA : ∀ x : ℝ, 0 ≤ x → hillDeriv p.alpha p.KMN x ≤ LA)
    (hbT : ∀ x : ℝ, 0 ≤ x → hillDeriv p.beta p.KMA x ≤ LT)
    (hbN : ∀ x : ℝ, 0 ≤ x → hillDeriv p.gamma p.KMT x ≤ LN)
    {A1 A2 : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) :
    |psiMap p A1 - psiMap p A2| ≤
      ((p.kNA * LA / p.kdA) * (p.kAT * LT / p.kdT) * (p.kTN * LN / (p.kr * p.r))) * |A1 - A2| := by
  have hT1 : 0 ≤ phiT p A1 := le_of_lt (phiT_pos p hA1)
  have hT2 : 0 ≤ phiT p A2 := le_of_lt (phiT_pos p hA2)
  have hN1 : 0 ≤ phiN p (phiT p A1) := le_of_lt (phiN_pos p (phiT_pos p hA1))
  have hN2 : 0 ≤ phiN p (phiT p A2) := le_of_lt (phiN_pos p (phiT_pos p hA2))
  have stepT : |phiT p A1 - phiT p A2| ≤ (p.kAT * LT / p.kdT) * |A1 - A2| := by
    unfold phiT
    have hsub :
        (p.kpT + p.kAT * hillFunc p.beta p.KMA A1) / p.kdT -
          (p.kpT + p.kAT * hillFunc p.beta p.KMA A2) / p.kdT =
          (p.kAT / p.kdT) * (hillFunc p.beta p.KMA A1 - hillFunc p.beta p.KMA A2) := by
      have : p.kdT ≠ 0 := ne_of_gt p.kdT_pos
      field_simp [this]
      ring
    rw [hsub, abs_mul, abs_of_pos (div_pos p.kAT_pos p.kdT_pos)]
    have hL := hillFunc_lipschitz_of_deriv_bound p.beta_ge_one p.KMA_pos hbT hA1 hA2
    have hk : 0 ≤ p.kAT / p.kdT := le_of_lt (div_pos p.kAT_pos p.kdT_pos)
    calc
      p.kAT / p.kdT * |hillFunc p.beta p.KMA A1 - hillFunc p.beta p.KMA A2|
          ≤ p.kAT / p.kdT * (LT * |A1 - A2|) := mul_le_mul_of_nonneg_left hL hk
      _ = p.kAT * LT / p.kdT * |A1 - A2| := by ring
  have stepN : |phiN p (phiT p A1) - phiN p (phiT p A2)| ≤
      (p.kTN * LN / (p.kr * p.r)) * |phiT p A1 - phiT p A2| := by
    unfold phiN
    have hkr : 0 < p.kr * p.r := mul_pos p.kr_pos p.r_pos
    have hsub :
        p.kTN * hillFunc p.gamma p.KMT (phiT p A1) / (p.kr * p.r) -
          p.kTN * hillFunc p.gamma p.KMT (phiT p A2) / (p.kr * p.r) =
          (p.kTN / (p.kr * p.r)) *
            (hillFunc p.gamma p.KMT (phiT p A1) - hillFunc p.gamma p.KMT (phiT p A2)) := by
      field_simp [ne_of_gt hkr]
    rw [hsub, abs_mul, abs_of_pos (div_pos p.kTN_pos hkr)]
    have hL := hillFunc_lipschitz_of_deriv_bound p.gamma_ge_one p.KMT_pos hbN hT1 hT2
    have hk : 0 ≤ p.kTN / (p.kr * p.r) := le_of_lt (div_pos p.kTN_pos hkr)
    calc
      p.kTN / (p.kr * p.r) *
            |hillFunc p.gamma p.KMT (phiT p A1) - hillFunc p.gamma p.KMT (phiT p A2)|
          ≤ p.kTN / (p.kr * p.r) * (LN * |phiT p A1 - phiT p A2|) :=
            mul_le_mul_of_nonneg_left hL hk
      _ = p.kTN * LN / (p.kr * p.r) * |phiT p A1 - phiT p A2| := by ring
  have stepA : |psiMap p A1 - psiMap p A2| ≤
      (p.kNA * LA / p.kdA) * |phiN p (phiT p A1) - phiN p (phiT p A2)| := by
    unfold psiMap phiA
    have hsub :
        (p.kpA + p.kNA * hillFunc p.alpha p.KMN (phiN p (phiT p A1))) / p.kdA -
          (p.kpA + p.kNA * hillFunc p.alpha p.KMN (phiN p (phiT p A2))) / p.kdA =
          (p.kNA / p.kdA) *
            (hillFunc p.alpha p.KMN (phiN p (phiT p A1)) -
              hillFunc p.alpha p.KMN (phiN p (phiT p A2))) := by
      have : p.kdA ≠ 0 := ne_of_gt p.kdA_pos
      field_simp [this]
      ring
    rw [hsub, abs_mul, abs_of_pos (div_pos p.kNA_pos p.kdA_pos)]
    have hL := hillFunc_lipschitz_of_deriv_bound p.alpha_ge_one p.KMN_pos hbA hN1 hN2
    have hk : 0 ≤ p.kNA / p.kdA := le_of_lt (div_pos p.kNA_pos p.kdA_pos)
    calc
      p.kNA / p.kdA *
            |hillFunc p.alpha p.KMN (phiN p (phiT p A1)) -
              hillFunc p.alpha p.KMN (phiN p (phiT p A2))|
          ≤ p.kNA / p.kdA * (LA * |phiN p (phiT p A1) - phiN p (phiT p A2)|) :=
            mul_le_mul_of_nonneg_left hL hk
      _ = p.kNA * LA / p.kdA * |phiN p (phiT p A1) - phiN p (phiT p A2)| := by ring
  have hcA : 0 ≤ p.kNA * LA / p.kdA := by
    have := p.kNA_pos; have := p.kdA_pos; positivity
  have hcN : 0 ≤ p.kTN * LN / (p.kr * p.r) := by
    have := p.kTN_pos; have := p.kr_pos; have := p.r_pos; positivity
  have hcT : 0 ≤ p.kAT * LT / p.kdT := by
    have := p.kAT_pos; have := p.kdT_pos; positivity
  calc
    |psiMap p A1 - psiMap p A2|
        ≤ (p.kNA * LA / p.kdA) * |phiN p (phiT p A1) - phiN p (phiT p A2)| := stepA
    _ ≤ (p.kNA * LA / p.kdA) * ((p.kTN * LN / (p.kr * p.r)) * |phiT p A1 - phiT p A2|) :=
          mul_le_mul_of_nonneg_left stepN hcA
    _ ≤ (p.kNA * LA / p.kdA) *
          ((p.kTN * LN / (p.kr * p.r)) * ((p.kAT * LT / p.kdT) * |A1 - A2|)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left stepT hcN) hcA
    _ = ((p.kNA * LA / p.kdA) * (p.kAT * LT / p.kdT) * (p.kTN * LN / (p.kr * p.r))) *
          |A1 - A2| := by ring

private lemma isATNEquil_iff_psi (p : ATNParams) (A T N : ℝ) :
    isATNEquil p A T N ↔ T = phiT p A ∧ N = phiN p T ∧ psiMap p A = A := by
  unfold isATNEquil atnRhsA atnRhsT atnRhsN psiMap phiA phiT phiN
  have hkdA : p.kdA ≠ 0 := ne_of_gt p.kdA_pos
  have hkdT : p.kdT ≠ 0 := ne_of_gt p.kdT_pos
  have hkr1 : p.kr ≠ 0 := ne_of_gt p.kr_pos
  have hkr2 : p.r ≠ 0 := ne_of_gt p.r_pos
  constructor
  · rintro ⟨hA, hT, hN⟩
    have hTeq : T = (p.kpT + p.kAT * hillFunc p.beta p.KMA A) / p.kdT := by
      field_simp [hkdT]; linarith
    have hNeq : N = p.kTN * hillFunc p.gamma p.KMT T / (p.kr * p.r) := by
      field_simp [hkr1, hkr2]; linarith
    refine ⟨hTeq, hNeq, ?_⟩
    rw [← hTeq, ← hNeq]
    field_simp [hkdA]
    linarith
  · rintro ⟨rfl, rfl, hPsi⟩
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hkdA] at hPsi ⊢; linarith
    · field_simp [hkdT]; ring
    · field_simp [hkr1, hkr2]; ring

private lemma exists_psi_fixed_point_between (p : ATNParams) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b)
    (hsign : (psiMap p a > a ∧ psiMap p b < b) ∨ (psiMap p a < a ∧ psiMap p b > b)) :
    ∃ A ∈ Set.Ioo a b, psiMap p A = A := by
  let g : ℝ → ℝ := fun x => psiMap p x - x
  have hcont : ContinuousOn g (Set.Icc a b) := by
    have h1 : ContinuousOn (psiMap p) (Set.Icc a b) :=
      (psiMap_continuousOn_nonneg p).mono fun x hx => le_trans ha hx.1
    exact h1.sub continuousOn_id
  rcases hsign with ⟨hga, hgb⟩ | ⟨hga, hgb⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (g b) (g a) := ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc' (le_of_lt hab) hcont hmem
    have hc_ne_a : c ≠ a := by
      rintro rfl; dsimp [g] at hgc; linarith
    have hc_ne_b : c ≠ b := by
      rintro rfl; dsimp [g] at hgc; linarith
    exact ⟨c, ⟨lt_of_le_of_ne hc.1 hc_ne_a.symm, lt_of_le_of_ne hc.2 hc_ne_b⟩,
      by dsimp [g] at hgc; linarith⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (g a) (g b) := ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    obtain ⟨c, hc, hgc⟩ := intermediate_value_Icc (le_of_lt hab) hcont hmem
    have hc_ne_a : c ≠ a := by
      rintro rfl; dsimp [g] at hgc; linarith
    have hc_ne_b : c ≠ b := by
      rintro rfl; dsimp [g] at hgc; linarith
    exact ⟨c, ⟨lt_of_le_of_ne hc.1 hc_ne_a.symm, lt_of_le_of_ne hc.2 hc_ne_b⟩,
      by dsimp [g] at hgc; linarith⟩

private lemma atnCharPoly_hurwitz_of_lt {d1 d2 d3 G : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hG0 : 0 ≤ G)
    (hGlt : G < d1 * d2 * d3) :
    ∀ lam : ℂ, atnCharPoly d1 d2 d3 G lam = 0 → lam.re < 0 := by
  intro lam hzero
  by_contra hge
  push Not at hge
  have hnorm1 : d1 ^ 2 ≤ Complex.normSq (lam + (d1 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [sq_nonneg lam.im]
  have hnorm2 : d2 ^ 2 ≤ Complex.normSq (lam + (d2 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [sq_nonneg lam.im]
  have hnorm3 : d3 ^ 2 ≤ Complex.normSq (lam + (d3 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [sq_nonneg lam.im]
  have heq : (lam + (d1 : ℂ)) * (lam + (d2 : ℂ)) * (lam + (d3 : ℂ)) = (G : ℂ) := by
    unfold atnCharPoly at hzero
    exact sub_eq_zero.mp hzero
  have hnsq := congrArg Complex.normSq heq
  rw [map_mul, map_mul, Complex.normSq_ofReal] at hnsq
  have h12 : d1 ^ 2 * d2 ^ 2 ≤
      Complex.normSq (lam + (d1 : ℂ)) * Complex.normSq (lam + (d2 : ℂ)) :=
    mul_le_mul hnorm1 hnorm2 (sq_nonneg d2) (le_trans (sq_nonneg d1) hnorm1)
  have h123 : d1 ^ 2 * d2 ^ 2 * d3 ^ 2 ≤
      Complex.normSq (lam + (d1 : ℂ)) * Complex.normSq (lam + (d2 : ℂ)) *
        Complex.normSq (lam + (d3 : ℂ)) :=
    mul_le_mul h12 hnorm3 (sq_nonneg d3) (le_trans (by positivity) h12)
  have hGsq : G * G < (d1 * d2 * d3) * (d1 * d2 * d3) := by nlinarith
  nlinarith

private lemma atnCharPoly_saddle_node_nonzero_re_neg {d1 d2 d3 : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) :
    ∀ lam : ℂ, lam ≠ 0 → atnCharPoly d1 d2 d3 (d1 * d2 * d3) lam = 0 → lam.re < 0 := by
  intro lam hne hzero
  by_contra hge
  push Not at hge
  have hstrict : lam.re > 0 ∨ lam.im ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    exact Complex.ext (le_antisymm h.1 hge) h.2
  have hnorm1 : d1 ^ 2 < Complex.normSq (lam + (d1 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    rcases hstrict with hre | him
    · nlinarith [sq_nonneg lam.im]
    · have : 0 < lam.im ^ 2 := sq_pos_of_ne_zero him
      nlinarith
  have hnorm2 : d2 ^ 2 ≤ Complex.normSq (lam + (d2 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [sq_nonneg lam.im]
  have hnorm3 : d3 ^ 2 ≤ Complex.normSq (lam + (d3 : ℂ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    nlinarith [sq_nonneg lam.im]
  have heq : (lam + (d1 : ℂ)) * (lam + (d2 : ℂ)) * (lam + (d3 : ℂ)) = ((d1 * d2 * d3 : ℝ) : ℂ) := by
    unfold atnCharPoly at hzero
    exact sub_eq_zero.mp hzero
  have hnsq := congrArg Complex.normSq heq
  rw [map_mul, map_mul, Complex.normSq_ofReal] at hnsq
  have h12 : d1 ^ 2 * d2 ^ 2 <
      Complex.normSq (lam + (d1 : ℂ)) * Complex.normSq (lam + (d2 : ℂ)) := by
    have h2pos : 0 < d2 ^ 2 := sq_pos_of_pos hd2
    have ha := mul_lt_mul_of_pos_right hnorm1 h2pos
    have hb := mul_le_mul_of_nonneg_left hnorm2 (le_of_lt (lt_trans (sq_pos_of_pos hd1) hnorm1))
    linarith
  have h123 : d1 ^ 2 * d2 ^ 2 * d3 ^ 2 <
      Complex.normSq (lam + (d1 : ℂ)) * Complex.normSq (lam + (d2 : ℂ)) *
        Complex.normSq (lam + (d3 : ℂ)) := by
    have h3pos : 0 < d3 ^ 2 := sq_pos_of_pos hd3
    have h12_pos : 0 < Complex.normSq (lam + (d1 : ℂ)) * Complex.normSq (lam + (d2 : ℂ)) :=
      lt_trans (by positivity) h12
    have ha := mul_lt_mul_of_pos_right h12 h3pos
    have hb := mul_le_mul_of_nonneg_left hnorm3 (le_of_lt h12_pos)
    linarith
  nlinarith

private lemma atnCharPoly_exists_pos_root_of_gt {d1 d2 d3 G : ℝ}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hGgt : d1 * d2 * d3 < G) :
    ∃ lam : ℝ, 0 < lam ∧ atnCharPolyReal d1 d2 d3 G lam = 0 := by
  have hcont : Continuous (atnCharPolyReal d1 d2 d3 G) := by
    unfold atnCharPolyReal; fun_prop
  have hG_pos : 0 < G := lt_trans (by positivity) hGgt
  set B : ℝ := G + 1
  have hB_pos : 0 < B := by dsimp [B]; linarith
  have hf0 : atnCharPolyReal d1 d2 d3 G 0 < 0 := by
    unfold atnCharPolyReal; linarith
  have hfB : 0 < atnCharPolyReal d1 d2 d3 G B := by
    unfold atnCharPolyReal
    have h1 : B < B + d1 := by linarith
    have h2 : 1 < B + d2 := by dsimp [B]; linarith
    have h3 : 1 < B + d3 := by dsimp [B]; linarith
    have hmul : B * 1 * 1 < (B + d1) * (B + d2) * (B + d3) := by
      have h12 : B * 1 < (B + d1) * (B + d2) := by nlinarith
      nlinarith
    dsimp [B] at hmul ⊢
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (atnCharPolyReal d1 d2 d3 G 0) (atnCharPolyReal d1 d2 d3 G B) :=
    ⟨le_of_lt hf0, le_of_lt hfB⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc (le_of_lt hB_pos) hcont.continuousOn hmem
  have hc_ne0 : c ≠ 0 := by rintro rfl; linarith
  exact ⟨c, lt_of_le_of_ne hc.1 hc_ne0.symm, hfc⟩

private lemma witnessBistable_bounds_and_equilibria :
    (∃ A_LRS ∈ Set.Ioo ((1 : ℝ) / 20) ((1 : ℝ) / 10),
      psiMap witnessBistableATN A_LRS = A_LRS ∧
      psiDeriv witnessBistableATN A_LRS < 1) ∧
    (∃ A_mid ∈ Set.Ioo ((3 : ℝ) / 20) ((1 : ℝ) / 5),
      psiMap witnessBistableATN A_mid = A_mid ∧
      1 < psiDeriv witnessBistableATN A_mid) ∧
    (∃ A_HRS ∈ Set.Ioo ((1 : ℝ) / 2) ((3 : ℝ) / 4),
      psiMap witnessBistableATN A_HRS = A_HRS ∧
      psiDeriv witnessBistableATN A_HRS < 1) := by
  have hp_a : psiMap witnessBistableATN ((1 : ℝ) / 20) > (1 : ℝ) / 20 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hp_b : psiMap witnessBistableATN ((1 : ℝ) / 10) < (1 : ℝ) / 10 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hp_c : psiMap witnessBistableATN ((3 : ℝ) / 20) < (3 : ℝ) / 20 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hp_d : psiMap witnessBistableATN ((1 : ℝ) / 5) > (1 : ℝ) / 5 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hp_e : psiMap witnessBistableATN ((1 : ℝ) / 2) > (1 : ℝ) / 2 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hp_f : psiMap witnessBistableATN ((3 : ℝ) / 4) < (3 : ℝ) / 4 := by
    unfold psiMap phiA phiN phiT hillFunc witnessBistableATN; norm_num
  have hK : (0 : ℝ) < (2 : ℝ) / 5 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A_LRS, hmem, hfp⟩ :=
      exists_psi_fixed_point_between witnessBistableATN (by norm_num) (by norm_num)
        (Or.inl ⟨hp_a, hp_b⟩)
    refine ⟨A_LRS, hmem, hfp, ?_⟩
    have hA0 : 0 ≤ A_LRS := by linarith [hmem.1]
    have hA_le : A_LRS ≤ (1 : ℝ) / 10 := le_of_lt hmem.2
    have hT_le : phiT witnessBistableATN A_LRS ≤ phiT witnessBistableATN ((1 : ℝ) / 10) :=
      le_of_lt (phiT_strictMono witnessBistableATN hA0 hmem.2)
    have hT0 : 0 ≤ phiT witnessBistableATN A_LRS := le_of_lt (phiT_pos witnessBistableATN hA0)
    have hN_le : phiN witnessBistableATN (phiT witnessBistableATN A_LRS) ≤
        phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10)) :=
      le_of_lt (phiN_strictMono witnessBistableATN hT0
        (phiT_strictMono witnessBistableATN hA0 hmem.2))
    have hN0 : 0 ≤ phiN witnessBistableATN (phiT witnessBistableATN A_LRS) :=
      le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN hA0))
    have hb1 : 3 * ((1 : ℝ) / 10) ^ 2 ≤ ((2 : ℝ) / 5) ^ 2 := by norm_num
    have hb2 : 3 * (phiT witnessBistableATN ((1 : ℝ) / 10)) ^ 2 ≤ ((2 : ℝ) / 5) ^ 2 := by
      unfold phiT hillFunc witnessBistableATN; norm_num
    have hb3 : 3 * (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10))) ^ 2 ≤
        ((2 : ℝ) / 5) ^ 2 := by
      unfold phiN phiT hillFunc witnessBistableATN; norm_num
    have hd1 : hillDeriv 2 ((2 : ℝ) / 5) A_LRS ≤ hillDeriv 2 ((2 : ℝ) / 5) ((1 : ℝ) / 10) :=
      hillDeriv_two_mono_le hK hA0 hA_le hb1
    have hd2 : hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_LRS) ≤
        hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN ((1 : ℝ) / 10)) :=
      hillDeriv_two_mono_le hK hT0 hT_le hb2
    have hd3 : hillDeriv 2 ((2 : ℝ) / 5) (phiN witnessBistableATN (phiT witnessBistableATN A_LRS)) ≤
        hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10))) :=
      hillDeriv_two_mono_le hK hN0 hN_le hb3
    have hpsi_le : psiDeriv witnessBistableATN A_LRS ≤
        psiDeriv witnessBistableATN ((1 : ℝ) / 10) := by
      unfold psiDeriv
      change ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN A_LRS)) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_LRS) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) A_LRS / 1) ≤
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10))) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiT witnessBistableATN ((1 : ℝ) / 10)) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) ((1 : ℝ) / 10) / 1)
      have hn1 := hillDeriv_nonneg 2 hK hA0
      have hn2 := hillDeriv_nonneg 2 hK hT0
      have hn3 := hillDeriv_nonneg 2 hK hN0
      have h12 :
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN A_LRS)) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_LRS) / (1 * 1)) ≤
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((1 : ℝ) / 10)) / (1 * 1)) := by
        nlinarith
      have h12_nonneg :
          0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 10))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((1 : ℝ) / 10)) / (1 * 1)) := by
        have h12_l :
            0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
                (phiN witnessBistableATN (phiT witnessBistableATN A_LRS)) / 1) *
              ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_LRS) / (1 * 1)) := by
          positivity
        linarith
      exact mul_le_mul h12 (by linarith) (by positivity) h12_nonneg
    have hval : psiDeriv witnessBistableATN ((1 : ℝ) / 10) < 1 := by
      unfold psiDeriv phiN phiT hillDeriv hillFunc witnessBistableATN; norm_num
    linarith
  · obtain ⟨A_mid, hmem, hfp⟩ :=
      exists_psi_fixed_point_between witnessBistableATN (by norm_num) (by norm_num)
        (Or.inr ⟨hp_c, hp_d⟩)
    refine ⟨A_mid, hmem, hfp, ?_⟩
    have hA0 : 0 ≤ A_mid := by linarith [hmem.1]
    have hT_ge : phiT witnessBistableATN ((3 : ℝ) / 20) ≤ phiT witnessBistableATN A_mid :=
      le_of_lt (phiT_strictMono witnessBistableATN (by norm_num) hmem.1)
    have hT_le : phiT witnessBistableATN A_mid ≤ phiT witnessBistableATN ((1 : ℝ) / 5) :=
      le_of_lt (phiT_strictMono witnessBistableATN hA0 hmem.2)
    have hN_ge : phiN witnessBistableATN (phiT witnessBistableATN ((3 : ℝ) / 20)) ≤
        phiN witnessBistableATN (phiT witnessBistableATN A_mid) :=
      le_of_lt (phiN_strictMono witnessBistableATN
        (le_of_lt (phiT_pos witnessBistableATN (by norm_num)))
        (phiT_strictMono witnessBistableATN (by norm_num) hmem.1))
    have hN_le : phiN witnessBistableATN (phiT witnessBistableATN A_mid) ≤
        phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 5)) :=
      le_of_lt (phiN_strictMono witnessBistableATN
        (le_of_lt (phiT_pos witnessBistableATN hA0))
        (phiT_strictMono witnessBistableATN hA0 hmem.2))
    have hb1 : 3 * A_mid ^ 2 ≤ ((2 : ℝ) / 5) ^ 2 := by
      have : A_mid ^ 2 ≤ ((1 : ℝ) / 5) ^ 2 := by nlinarith [hmem.1, hmem.2]
      linarith
    have hb2 : 3 * (phiT witnessBistableATN A_mid) ^ 2 ≤ ((2 : ℝ) / 5) ^ 2 := by
      have ht0 : 0 ≤ phiT witnessBistableATN A_mid := le_of_lt (phiT_pos witnessBistableATN hA0)
      have ht_ub : 3 * (phiT witnessBistableATN ((1 : ℝ) / 5)) ^ 2 ≤ ((2 : ℝ) / 5) ^ 2 := by
        unfold phiT hillFunc witnessBistableATN; norm_num
      nlinarith
    have hb3 : 3 * (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) ^ 2 ≤
        ((2 : ℝ) / 5) ^ 2 := by
      have hn0 : 0 ≤ phiN witnessBistableATN (phiT witnessBistableATN A_mid) :=
        le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN hA0))
      have hn_ub : 3 * (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 5))) ^ 2 ≤
          ((2 : ℝ) / 5) ^ 2 := by
        unfold phiN phiT hillFunc witnessBistableATN; norm_num
      nlinarith
    have hd1 : hillDeriv 2 ((2 : ℝ) / 5) ((3 : ℝ) / 20) ≤ hillDeriv 2 ((2 : ℝ) / 5) A_mid :=
      hillDeriv_two_mono_le hK (by norm_num) (le_of_lt hmem.1) hb1
    have hd2 : hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN ((3 : ℝ) / 20)) ≤
        hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_mid) :=
      hillDeriv_two_mono_le hK (le_of_lt (phiT_pos witnessBistableATN (by norm_num))) hT_ge hb2
    have hd3 : hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((3 : ℝ) / 20))) ≤
        hillDeriv 2 ((2 : ℝ) / 5) (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) :=
      hillDeriv_two_mono_le hK
        (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN (by norm_num))))
        hN_ge hb3
    have hpsi_ge : psiDeriv witnessBistableATN ((3 : ℝ) / 20) ≤
        psiDeriv witnessBistableATN A_mid := by
      unfold psiDeriv
      change ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((3 : ℝ) / 20))) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiT witnessBistableATN ((3 : ℝ) / 20)) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) ((3 : ℝ) / 20) / 1) ≤
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_mid) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) A_mid / 1)
      have hn1 := hillDeriv_nonneg 2 hK (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 20)
      have hn2 := hillDeriv_nonneg 2 hK (le_of_lt (phiT_pos witnessBistableATN (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 20)))
      have hn3 := hillDeriv_nonneg 2 hK
        (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 20))))
      have h12 :
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((3 : ℝ) / 20))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((3 : ℝ) / 20)) / (1 * 1)) ≤
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_mid) / (1 * 1)) := by
        nlinarith
      have h12_r :
          0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_mid) / (1 * 1)) := by
        have : 0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((3 : ℝ) / 20))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((3 : ℝ) / 20)) / (1 * 1)) := by positivity
        linarith
      exact mul_le_mul h12 (by linarith) (by positivity) h12_r
    have hval : 1 < psiDeriv witnessBistableATN ((3 : ℝ) / 20) := by
      unfold psiDeriv phiN phiT hillDeriv hillFunc witnessBistableATN; norm_num
    linarith
  · obtain ⟨A_HRS, hmem, hfp⟩ :=
      exists_psi_fixed_point_between witnessBistableATN (by norm_num) (by norm_num)
        (Or.inl ⟨hp_e, hp_f⟩)
    refine ⟨A_HRS, hmem, hfp, ?_⟩
    have hA_ge : (1 : ℝ) / 2 ≤ A_HRS := le_of_lt hmem.1
    have hT_ge : phiT witnessBistableATN ((1 : ℝ) / 2) ≤ phiT witnessBistableATN A_HRS :=
      le_of_lt (phiT_strictMono witnessBistableATN (by norm_num) hmem.1)
    have hN_ge : phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2)) ≤
        phiN witnessBistableATN (phiT witnessBistableATN A_HRS) :=
      le_of_lt (phiN_strictMono witnessBistableATN
        (le_of_lt (phiT_pos witnessBistableATN (by norm_num)))
        (phiT_strictMono witnessBistableATN (by norm_num) hmem.1))
    have hb1 : ((2 : ℝ) / 5) ^ 2 ≤ 3 * ((1 : ℝ) / 2) ^ 2 := by norm_num
    have hb2 : ((2 : ℝ) / 5) ^ 2 ≤ 3 * (phiT witnessBistableATN ((1 : ℝ) / 2)) ^ 2 := by
      unfold phiT hillFunc witnessBistableATN; norm_num
    have hb3 : ((2 : ℝ) / 5) ^ 2 ≤
        3 * (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2))) ^ 2 := by
      unfold phiN phiT hillFunc witnessBistableATN; norm_num
    have hd1 : hillDeriv 2 ((2 : ℝ) / 5) A_HRS ≤ hillDeriv 2 ((2 : ℝ) / 5) ((1 : ℝ) / 2) :=
      hillDeriv_two_anti_ge hK (by norm_num) hA_ge hb1
    have hd2 : hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_HRS) ≤
        hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN ((1 : ℝ) / 2)) :=
      hillDeriv_two_anti_ge hK (le_of_lt (phiT_pos witnessBistableATN (by norm_num))) hT_ge hb2
    have hd3 : hillDeriv 2 ((2 : ℝ) / 5) (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) ≤
        hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2))) :=
      hillDeriv_two_anti_ge hK
        (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN (by norm_num))))
        hN_ge hb3
    have hA0 : 0 ≤ A_HRS := by linarith [hmem.1]
    have hpsi_le : psiDeriv witnessBistableATN A_HRS ≤
        psiDeriv witnessBistableATN ((1 : ℝ) / 2) := by
      unfold psiDeriv
      change ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_HRS) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) A_HRS / 1) ≤
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2))) / 1) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
          (phiT witnessBistableATN ((1 : ℝ) / 2)) / (1 * 1)) *
        ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) ((1 : ℝ) / 2) / 1)
      have hn1 := hillDeriv_nonneg 2 hK hA0
      have hn2 := hillDeriv_nonneg 2 hK (le_of_lt (phiT_pos witnessBistableATN hA0))
      have hn3 := hillDeriv_nonneg 2 hK
        (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN hA0)))
      have h12 :
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_HRS) / (1 * 1)) ≤
          ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((1 : ℝ) / 2)) / (1 * 1)) := by
        nlinarith
      have h12_r :
          0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2))) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiT witnessBistableATN ((1 : ℝ) / 2)) / (1 * 1)) := by
        have : 0 ≤ ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5)
              (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) / 1) *
            ((9 : ℝ) / 10 * hillDeriv 2 ((2 : ℝ) / 5) (phiT witnessBistableATN A_HRS) / (1 * 1)) := by
          positivity
        linarith
      exact mul_le_mul h12 (by linarith) (by positivity) h12_r
    have hval : psiDeriv witnessBistableATN ((1 : ℝ) / 2) < 1 := by
      unfold psiDeriv phiN phiT hillDeriv hillFunc witnessBistableATN; norm_num
    linarith

/-! ### Theorem Suite 1: Hill Activation Kinetics, Inflection Point, Sharp Max Slope & Lipschitz -/

/-- **Suite 1 (`Eq. 1`, p. 8)**:
    Proves all analytic properties of the AT[N] Hill activation function `H_n(x, K) = x^n / (K^n + x^n)`:
    exact range `[0, 1)` (`(0, 1)` on `x > 0`), half-saturation `H_n(K, K) = 1/2`, strict
    monotonicity in `x` and anti-monotonicity in `K`, exact `HasDerivAt` and logistic-type identity
    `H_n'(x, K) = (n / x) H_n(x, K) (1 - H_n(x, K))`, universal slope bound `H_n'(x, K) <= n / K`
    for all `n >= 1`, exact weighted-AM-GM sharp global maximum slope `hillMaxSlopeReal n K` for
    all `n >= 2` (attained at `hillInflectionReal n K`), exact quadratic Hill (`n = 2`) unique peak
    `3 sqrt 3 / (8 K)` at `K / sqrt 3`, piecewise monotonicity of `H_2'`, and sharp global
    Lipschitz bounds on `[0, infty)`. -/
theorem solution_hill_activation_sharp_slope_and_lipschitz :
    (∀ (n : ℕ) (K x : ℝ), 1 ≤ n → 0 < K → 0 ≤ x →
      hillFunc n K 0 = 0 ∧
      hillFunc n K K = (1 : ℝ) / 2 ∧
      0 ≤ hillFunc n K x ∧ hillFunc n K x < 1 ∧
      (0 < x → 0 < hillFunc n K x)) ∧
    (∀ (n : ℕ) (K x1 x2 : ℝ), 1 ≤ n → 0 < K → 0 ≤ x1 → x1 < x2 →
      hillFunc n K x1 < hillFunc n K x2) ∧
    (∀ (n : ℕ) (K1 K2 x : ℝ), 1 ≤ n → 0 < K1 → K1 < K2 → 0 < x →
      hillFunc n K2 x < hillFunc n K1 x) ∧
    (∀ (n : ℕ) (K x : ℝ), 1 ≤ n → 0 < K → 0 ≤ x →
      HasDerivAt (hillFunc n K) (hillDeriv n K x) x ∧
      0 ≤ hillDeriv n K x ∧
      hillDeriv n K x ≤ (n : ℝ) / K ∧
      (0 < x → hillDeriv n K x = ((n : ℝ) / x) * hillFunc n K x * (1 - hillFunc n K x))) ∧
    (∀ (n : ℕ) (K x : ℝ), 2 ≤ n → 0 < K → 0 ≤ x →
      hillDeriv n K 0 = 0 ∧
      hillDeriv n K x ≤ hillMaxSlopeReal n K ∧
      hillDeriv n K (hillInflectionReal n K) = hillMaxSlopeReal n K) ∧
    (∀ (K x : ℝ), 0 < K → 0 ≤ x →
      hillDeriv 2 K (hillInflection2 K) = hillMaxSlope2 K ∧
      hillDeriv 2 K x ≤ hillMaxSlope2 K ∧
      (x ≠ hillInflection2 K → hillDeriv 2 K x < hillMaxSlope2 K)) ∧
    (∀ (n : ℕ) (K x1 x2 : ℝ), 1 ≤ n → 0 < K → 0 ≤ x1 → 0 ≤ x2 →
      |hillFunc n K x1 - hillFunc n K x2| ≤ ((n : ℝ) / K) * |x1 - x2|) ∧
    (∀ (n : ℕ) (K x1 x2 : ℝ), 2 ≤ n → 0 < K → 0 ≤ x1 → 0 ≤ x2 →
      |hillFunc n K x1 - hillFunc n K x2| ≤ hillMaxSlopeReal n K * |x1 - x2|) ∧
    (∀ (K x1 x2 : ℝ), 0 < K → 0 ≤ x1 → 0 ≤ x2 →
      |hillFunc 2 K x1 - hillFunc 2 K x2| ≤ hillMaxSlope2 K * |x1 - x2|) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n K x hn hK hx
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
    have hKn : 0 < K ^ n := pow_pos hK n
    refine ⟨?_, ?_, hillFunc_nonneg n hK hx, hillFunc_lt_one n hK hx, hillFunc_pos n hK⟩
    · unfold hillFunc; rw [zero_pow hn0]; simp
    · unfold hillFunc; field_simp [ne_of_gt hKn]; ring
  · intro n K x1 x2 hn hK hx1 hlt
    exact hillFunc_strictMono hn hK hx1 hlt
  · intro n K1 K2 x hn hK1 hKlt hx
    exact hillFunc_strictAnti_K hn hK1 hKlt hx
  · intro n K x hn hK hx
    refine ⟨hasDerivAt_hillFunc hn hK hx, hillDeriv_nonneg n hK hx,
      hillDeriv_le_coarse hn hK hx, ?_⟩
    intro hx_pos
    unfold hillDeriv hillFunc
    have hden : K ^ n + x ^ n ≠ 0 := by
      have : 0 < K ^ n := pow_pos hK n
      have : 0 < x ^ n := pow_pos hx_pos n
      linarith
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hpow : x ^ (n - 1) * x = x ^ n := by
      cases n with
      | zero => omega
      | succ m => simp [pow_succ]
    field_simp [hden, hx_ne]
    rw [mul_assoc, hpow]
    ring
  · intro n K x hn hK hx
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub_ne : n - 1 ≠ 0 := by omega
    refine ⟨?_, hillDeriv_le_sharp_general hn hK hx, ?_⟩
    · unfold hillDeriv; rw [zero_pow hsub_ne]; simp
    · unfold hillDeriv hillInflectionReal hillMaxSlopeReal
      set u : ℝ := ((n : ℝ) - 1) / ((n : ℝ) + 1)
      have hu_pos : 0 < u := by
        dsimp [u]
        have : 0 < (n : ℝ) - 1 := by linarith
        positivity
      set r : ℝ := u ^ ((1 : ℝ) / (n : ℝ))
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hu_pos _
      have hr_pow_n : r ^ n = u := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]
        have : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by field_simp [ne_of_gt hn_pos]
        rw [this, Real.rpow_one]
      have hr_pow_sub : r ^ (n - 1) = u ^ (((n : ℝ) - 1) / (n : ℝ)) := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hu_pos)]
        rw [Nat.cast_sub (show 1 ≤ n by omega)]
        push_cast
        congr 1; ring
      have hK_ne : K ≠ 0 := ne_of_gt hK
      have hKn_ne : K ^ n ≠ 0 := pow_ne_zero n hK_ne
      have hKpow : K ^ (n - 1) * K = K ^ n := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ]
      rw [mul_pow, mul_pow, hr_pow_n, hr_pow_sub]
      have h1u : 1 + u = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
        dsimp [u]
        have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hnp1]; ring
      have hden_fac : K ^ n + K ^ n * u = K ^ n * (2 * (n : ℝ) / ((n : ℝ) + 1)) := by
        rw [← mul_one_add, h1u]
      rw [hden_fac, mul_pow]
      have hnum_fac : (n : ℝ) * K ^ n * (K ^ (n - 1) * u ^ (((n : ℝ) - 1) / (n : ℝ))) =
          ((n : ℝ) / K) * (K ^ n) ^ 2 * u ^ (((n : ℝ) - 1) / (n : ℝ)) := by
        have h1 : (K ^ (n - 1) * K) = K ^ n := hKpow
        field_simp [hK_ne]
        nlinarith [h1]
      rw [hnum_fac]
      have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
      have hnp1_pos : 0 < (n : ℝ) + 1 := by linarith
      have hnm1_pos : 0 < (n : ℝ) - 1 := by linarith
      have hcancel :
          ((n : ℝ) / K) * (K ^ n) ^ 2 * u ^ (((n : ℝ) - 1) / (n : ℝ)) /
              ((K ^ n) ^ 2 * (2 * (n : ℝ) / ((n : ℝ) + 1)) ^ 2) =
            ((n : ℝ) / K) *
              ((((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (2 : ℝ) *
                u ^ (((n : ℝ) - 1) / (n : ℝ))) := by
        have h2n_ne : 2 * (n : ℝ) ≠ 0 := ne_of_gt h2n_pos
        have hnp1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hnp1_pos
        rw [Real.rpow_two]
        field_simp [hK_ne, hKn_ne, h2n_ne, hnp1_ne]
      rw [hcancel]
      have hsplit : (((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (2 : ℝ) =
          (((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (((n : ℝ) + 1) / (n : ℝ)) *
          (((n : ℝ) + 1) / (2 * (n : ℝ))) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
        rw [← Real.rpow_add (div_pos hnp1_pos h2n_pos)]
        congr 1
        field_simp [ne_of_gt hn_pos]
        ring
      rw [hsplit, mul_assoc, ← Real.mul_rpow (le_of_lt (div_pos hnp1_pos h2n_pos)) (le_of_lt hu_pos)]
      have hprod : ((n : ℝ) + 1) / (2 * (n : ℝ)) * u = ((n : ℝ) - 1) / (2 * (n : ℝ)) := by
        dsimp [u]
        field_simp [ne_of_gt hn_pos, ne_of_gt hnp1_pos]
      rw [hprod]
      ring
  · intro K x hK hx
    refine ⟨?_, hillDeriv_two_le_sharp hK hx, hillDeriv_two_lt_sharp hK hx⟩
    unfold hillDeriv hillInflection2 hillMaxSlope2
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hK_ne : K ≠ 0 := ne_of_gt hK
    have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
    norm_num
    rw [div_pow, hsq3]
    field_simp [hK_ne, hs3_ne]
    nlinarith
  · intro n K x1 x2 hn hK hx1 hx2
    exact hillFunc_lipschitz_of_deriv_bound hn hK
      (fun y hy => hillDeriv_le_coarse hn hK hy) hx1 hx2
  · intro n K x1 x2 hn hK hx1 hx2
    exact hillFunc_lipschitz_of_deriv_bound (by omega) hK
      (fun y hy => hillDeriv_le_sharp_general hn hK hy) hx1 hx2
  · intro K x1 x2 hK hx1 hx2
    exact hillFunc_lipschitz_of_deriv_bound (by decide) hK
      (fun y hy => hillDeriv_two_le_sharp hK hy) hx1 hx2

/-! ### Theorem Suite 2: Coupled AT[N] Reduction, Trapping Box & Constructive Bistability -/

/-- **Suite 2 (`Eq. 1`, pp. 7-9)**:
    Establishes the global equilibrium geometry of the local coupled AT[N] reaction system:
    (1) positive invariance of the compact trapping box `[A_min, A_max] x [T_min, T_max] x [0, N_max]`
    with inward-pointing boundary vector field and strict interior localization of every nonnegative
    equilibrium;
    (2) exact bijection between 3D AT[N] equilibria and fixed points of the strictly increasing
    smooth 1D feedback map `Psi = phiA o phiN o phiT`, guaranteeing existence of at least one
    equilibrium for every positive parameter tuple;
    (3) global Banach contraction uniqueness when `coarseMaxLoopGain < 1` (or `sharpMaxLoopGain2 < 1`
    for `alpha = beta = gamma = 2`), proving bistability strictly requires supercritical loop gain;
    (4) constructive bistability on the biologically normalized witness `witnessBistableATN` in
    `(0, 1)^3`, proving existence of three strictly ordered equilibria `LRS < Saddle < HRS` with
    `Psi'(A_LRS*) < 1`, `Psi'(A_mid*) > 1`, and `Psi'(A_HRS*) < 1`. -/
theorem solution_atn_bistability_trapping_and_reduction :
    (∀ (p : ATNParams) (A T N : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ N →
      (A ≤ boxAmin p → 0 ≤ atnRhsA p A T N) ∧
      (boxAmax p ≤ A → atnRhsA p A T N < 0) ∧
      (T ≤ boxTmin p → 0 ≤ atnRhsT p A T N) ∧
      (boxTmax p ≤ T → atnRhsT p A T N < 0) ∧
      (N = 0 → 0 ≤ atnRhsN p A T N) ∧
      (boxNmax p ≤ N → atnRhsN p A T N < 0)) ∧
    (∀ (p : ATNParams) (A T N : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ N → isATNEquil p A T N →
      boxAmin p < A ∧ A < boxAmax p ∧
      boxTmin p < T ∧ T < boxTmax p ∧
      0 < N ∧ N < boxNmax p) ∧
    (∀ (p : ATNParams) (A T N : ℝ),
      isATNEquil p A T N ↔ T = phiT p A ∧ N = phiN p T ∧ psiMap p A = A) ∧
    (∀ (p : ATNParams),
      (∀ A1 A2 : ℝ, 0 ≤ A1 → A1 < A2 → psiMap p A1 < psiMap p A2) ∧
      (∀ A : ℝ, 0 ≤ A → HasDerivAt (psiMap p) (psiDeriv p A) A) ∧
      (∃ A ∈ Set.Ioo (boxAmin p) (boxAmax p),
        isATNEquil p A (phiT p A) (phiN p (phiT p A)))) ∧
    (∀ (p : ATNParams) (A1 A2 : ℝ), 0 ≤ A1 → 0 ≤ A2 →
      |psiMap p A1 - psiMap p A2| ≤ coarseMaxLoopGain p * |A1 - A2|) ∧
    (∀ (p : ATNParams), coarseMaxLoopGain p < 1 →
      ∀ A1 T1 N1 A2 T2 N2 : ℝ, 0 ≤ A1 → 0 ≤ A2 →
        isATNEquil p A1 T1 N1 → isATNEquil p A2 T2 N2 →
        A1 = A2 ∧ T1 = T2 ∧ N1 = N2) ∧
    (∀ (p : ATNParams), p.alpha = 2 → p.beta = 2 → p.gamma = 2 →
      (∀ A1 A2 : ℝ, 0 ≤ A1 → 0 ≤ A2 →
        |psiMap p A1 - psiMap p A2| ≤ sharpMaxLoopGain2 p * |A1 - A2|) ∧
      (sharpMaxLoopGain2 p < 1 →
        ∀ A1 T1 N1 A2 T2 N2 : ℝ, 0 ≤ A1 → 0 ≤ A2 →
          isATNEquil p A1 T1 N1 → isATNEquil p A2 T2 N2 →
          A1 = A2 ∧ T1 = T2 ∧ N1 = N2)) ∧
    (∃ A_LRS A_mid A_HRS : ℝ,
      (1 : ℝ) / 20 < A_LRS ∧ A_LRS < (1 : ℝ) / 10 ∧
      (3 : ℝ) / 20 < A_mid ∧ A_mid < (1 : ℝ) / 5 ∧
      (1 : ℝ) / 2 < A_HRS ∧ A_HRS < (3 : ℝ) / 4 ∧
      isATNEquil witnessBistableATN A_LRS
        (phiT witnessBistableATN A_LRS) (phiN witnessBistableATN (phiT witnessBistableATN A_LRS)) ∧
      isATNEquil witnessBistableATN A_mid
        (phiT witnessBistableATN A_mid) (phiN witnessBistableATN (phiT witnessBistableATN A_mid)) ∧
      isATNEquil witnessBistableATN A_HRS
        (phiT witnessBistableATN A_HRS) (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) ∧
      phiT witnessBistableATN A_LRS < phiT witnessBistableATN A_mid ∧
      phiT witnessBistableATN A_mid < phiT witnessBistableATN A_HRS ∧
      phiN witnessBistableATN (phiT witnessBistableATN A_LRS) <
        phiN witnessBistableATN (phiT witnessBistableATN A_mid) ∧
      phiN witnessBistableATN (phiT witnessBistableATN A_mid) <
        phiN witnessBistableATN (phiT witnessBistableATN A_HRS) ∧
      psiDeriv witnessBistableATN A_LRS < 1 ∧
      1 < psiDeriv witnessBistableATN A_mid ∧
      psiDeriv witnessBistableATN A_HRS < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p A T N hA hT hN
    have hHA0 := hillFunc_nonneg p.alpha p.KMN_pos hN
    have hHA1 := hillFunc_lt_one p.alpha p.KMN_pos hN
    have hHT0 := hillFunc_nonneg p.beta p.KMA_pos hA
    have hHT1 := hillFunc_lt_one p.beta p.KMA_pos hA
    have hHN0 := hillFunc_nonneg p.gamma p.KMT_pos hT
    have hHN1 := hillFunc_lt_one p.gamma p.KMT_pos hT
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hle
      unfold atnRhsA
      unfold boxAmin at hle
      have : p.kdA * A ≤ p.kpA := (le_div_iff₀' p.kdA_pos).mp hle
      have := p.kNA_pos
      nlinarith
    · intro hge
      unfold atnRhsA
      unfold boxAmax at hge
      have : p.kpA + p.kNA ≤ p.kdA * A := (div_le_iff₀' p.kdA_pos).mp hge
      have := p.kNA_pos
      nlinarith
    · intro hle
      unfold atnRhsT
      unfold boxTmin at hle
      have : p.kdT * T ≤ p.kpT := (le_div_iff₀' p.kdT_pos).mp hle
      have := p.kAT_pos
      nlinarith
    · intro hge
      unfold atnRhsT
      unfold boxTmax at hge
      have : p.kpT + p.kAT ≤ p.kdT * T := (div_le_iff₀' p.kdT_pos).mp hge
      have := p.kAT_pos
      nlinarith
    · rintro rfl
      unfold atnRhsN
      have := p.kTN_pos
      nlinarith
    · intro hge
      unfold atnRhsN
      unfold boxNmax at hge
      have hkr := mul_pos p.kr_pos p.r_pos
      have : p.kTN ≤ p.kr * p.r * N := (div_le_iff₀' hkr).mp hge
      have := p.kTN_pos
      nlinarith
  · intro p A T N hA _hT _hN heq
    obtain ⟨rfl, rfl, hPsi⟩ := (isATNEquil_iff_psi p A T N).mp heq
    have hT_pos : 0 < phiT p A := phiT_pos p hA
    have hN_pos : 0 < phiN p (phiT p A) := phiN_pos p hT_pos
    have hAb := phiA_bounds p hN_pos
    have hA_pos : 0 < A := by
      have : 0 < boxAmin p := div_pos p.kpA_pos p.kdA_pos
      unfold psiMap at hPsi
      linarith
    have hHT0 := hillFunc_pos p.beta p.KMA_pos hA_pos
    have hHT1 := hillFunc_lt_one p.beta p.KMA_pos hA
    have hHN1 := hillFunc_lt_one p.gamma p.KMT_pos (le_of_lt hT_pos)
    refine ⟨?_, ?_, ?_, ?_, hN_pos, ?_⟩
    · unfold psiMap at hPsi; linarith
    · unfold psiMap at hPsi; linarith
    · unfold boxTmin phiT
      exact div_lt_div_of_pos_right (by have := p.kAT_pos; nlinarith) p.kdT_pos
    · unfold boxTmax phiT
      exact div_lt_div_of_pos_right (by have := p.kAT_pos; nlinarith) p.kdT_pos
    · unfold boxNmax phiN
      have hkr := mul_pos p.kr_pos p.r_pos
      exact div_lt_div_of_pos_right (by have := p.kTN_pos; nlinarith) hkr
  · exact isATNEquil_iff_psi
  · intro p
    refine ⟨fun A1 A2 hA1 hlt => psiMap_strictMono p hA1 hlt,
      fun A hA => hasDerivAt_psiMap p hA, ?_⟩
    have hAmin_pos : 0 < boxAmin p := div_pos p.kpA_pos p.kdA_pos
    have hAmax_gt : boxAmin p < boxAmax p := by
      unfold boxAmin boxAmax
      exact div_lt_div_of_pos_right (by linarith [p.kNA_pos]) p.kdA_pos
    have hga : psiMap p (boxAmin p) > boxAmin p :=
      (phiA_bounds p (phiN_pos p (phiT_pos p (le_of_lt hAmin_pos)))).1
    have hgb : psiMap p (boxAmax p) < boxAmax p :=
      (phiA_bounds p (phiN_pos p (phiT_pos p (le_of_lt (lt_trans hAmin_pos hAmax_gt))))).2
    obtain ⟨A, hmem, hfp⟩ :=
      exists_psi_fixed_point_between p (le_of_lt hAmin_pos) hAmax_gt (Or.inl ⟨hga, hgb⟩)
    exact ⟨A, hmem, (isATNEquil_iff_psi p A _ _).mpr ⟨rfl, rfl, hfp⟩⟩
  · intro p A1 A2 hA1 hA2
    have hKMN := p.KMN_pos; have hKMA := p.KMA_pos; have hKMT := p.KMT_pos
    have h := psiMap_lipschitz_of_bounds p
      (LA := (p.alpha : ℝ) / p.KMN) (LT := (p.beta : ℝ) / p.KMA) (LN := (p.gamma : ℝ) / p.KMT)
      (by positivity) (by positivity) (by positivity)
      (fun x hx => hillDeriv_le_coarse p.alpha_ge_one p.KMN_pos hx)
      (fun x hx => hillDeriv_le_coarse p.beta_ge_one p.KMA_pos hx)
      (fun x hx => hillDeriv_le_coarse p.gamma_ge_one p.KMT_pos hx)
      hA1 hA2
    refine le_trans h (le_of_eq ?_)
    unfold coarseMaxLoopGain
    ring
  · intro p hlt A1 T1 N1 A2 T2 N2 hA1 hA2 heq1 heq2
    obtain ⟨rfl, rfl, hfp1⟩ := (isATNEquil_iff_psi p A1 T1 N1).mp heq1
    obtain ⟨rfl, rfl, hfp2⟩ := (isATNEquil_iff_psi p A2 T2 N2).mp heq2
    have hKMN := p.KMN_pos; have hKMA := p.KMA_pos; have hKMT := p.KMT_pos
    have hlip := psiMap_lipschitz_of_bounds p
      (LA := (p.alpha : ℝ) / p.KMN) (LT := (p.beta : ℝ) / p.KMA) (LN := (p.gamma : ℝ) / p.KMT)
      (by positivity) (by positivity) (by positivity)
      (fun x hx => hillDeriv_le_coarse p.alpha_ge_one p.KMN_pos hx)
      (fun x hx => hillDeriv_le_coarse p.beta_ge_one p.KMA_pos hx)
      (fun x hx => hillDeriv_le_coarse p.gamma_ge_one p.KMT_pos hx)
      hA1 hA2
    have heq_gain :
        (p.kNA * ((p.alpha : ℝ) / p.KMN) / p.kdA) *
          (p.kAT * ((p.beta : ℝ) / p.KMA) / p.kdT) *
          (p.kTN * ((p.gamma : ℝ) / p.KMT) / (p.kr * p.r)) = coarseMaxLoopGain p := by
      unfold coarseMaxLoopGain; ring
    rw [heq_gain, hfp1, hfp2] at hlip
    have hAeq : A1 = A2 := by
      have h0 : |A1 - A2| = 0 := by nlinarith [abs_nonneg (A1 - A2)]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    subst hAeq
    exact ⟨rfl, rfl, rfl⟩
  · intro p ha hb hg
    have hlip_all : ∀ A1 A2 : ℝ, 0 ≤ A1 → 0 ≤ A2 →
        |psiMap p A1 - psiMap p A2| ≤ sharpMaxLoopGain2 p * |A1 - A2| := by
      intro A1 A2 hA1 hA2
      have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have h := psiMap_lipschitz_of_bounds p
        (LA := hillMaxSlope2 p.KMN) (LT := hillMaxSlope2 p.KMA) (LN := hillMaxSlope2 p.KMT)
        (by unfold hillMaxSlope2; have := p.KMN_pos; positivity)
        (by unfold hillMaxSlope2; have := p.KMA_pos; positivity)
        (by unfold hillMaxSlope2; have := p.KMT_pos; positivity)
        (fun x hx => by rw [ha]; exact hillDeriv_two_le_sharp p.KMN_pos hx)
        (fun x hx => by rw [hb]; exact hillDeriv_two_le_sharp p.KMA_pos hx)
        (fun x hx => by rw [hg]; exact hillDeriv_two_le_sharp p.KMT_pos hx)
        hA1 hA2
      exact h
    refine ⟨hlip_all, ?_⟩
    intro hlt A1 T1 N1 A2 T2 N2 hA1 hA2 heq1 heq2
    obtain ⟨rfl, rfl, hfp1⟩ := (isATNEquil_iff_psi p A1 T1 N1).mp heq1
    obtain ⟨rfl, rfl, hfp2⟩ := (isATNEquil_iff_psi p A2 T2 N2).mp heq2
    have hlip := hlip_all A1 A2 hA1 hA2
    rw [hfp1, hfp2] at hlip
    have hAeq : A1 = A2 := by
      have h0 : |A1 - A2| = 0 := by nlinarith [abs_nonneg (A1 - A2)]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    subst hAeq
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨⟨A_LRS, hLRS_mem, hLRS_fp, hLRS_d⟩,
            ⟨A_mid, hmid_mem, hmid_fp, hmid_d⟩,
            ⟨A_HRS, hHRS_mem, hHRS_fp, hHRS_d⟩⟩ := witnessBistable_bounds_and_equilibria
    have hA_LRS_0 : 0 ≤ A_LRS := by linarith [hLRS_mem.1]
    have hA_mid_0 : 0 ≤ A_mid := by linarith [hmid_mem.1]
    have h12 : A_LRS < A_mid := by linarith [hLRS_mem.2, hmid_mem.1]
    have h23 : A_mid < A_HRS := by linarith [hmid_mem.2, hHRS_mem.1]
    have hT12 := phiT_strictMono witnessBistableATN hA_LRS_0 h12
    have hT23 := phiT_strictMono witnessBistableATN hA_mid_0 h23
    have hN12 := phiN_strictMono witnessBistableATN
      (le_of_lt (phiT_pos witnessBistableATN hA_LRS_0)) hT12
    have hN23 := phiN_strictMono witnessBistableATN
      (le_of_lt (phiT_pos witnessBistableATN hA_mid_0)) hT23
    exact ⟨A_LRS, A_mid, A_HRS,
      hLRS_mem.1, hLRS_mem.2, hmid_mem.1, hmid_mem.2, hHRS_mem.1, hHRS_mem.2,
      (isATNEquil_iff_psi _ _ _ _).mpr ⟨rfl, rfl, hLRS_fp⟩,
      (isATNEquil_iff_psi _ _ _ _).mpr ⟨rfl, rfl, hmid_fp⟩,
      (isATNEquil_iff_psi _ _ _ _).mpr ⟨rfl, rfl, hHRS_fp⟩,
      hT12, hT23, hN12, hN23, hLRS_d, hmid_d, hHRS_d⟩

/-! ### Theorem Suite 3: 3x3 Local AT[N] Jacobian, Metzler Structure & Complex Routh-Hurwitz -/

/-- **Suite 3 (`Eq. 1`, p. 9)**:
    Proves the exact spectral and Routh-Hurwitz stability theory of the `3 x 3` local AT[N]
    positive-feedback Jacobian `J`:
    (1) exact trace `-(d_1 + d_2 + d_3) < 0`, determinant `-(d_1 d_2 d_3 - g_NA g_AT g_TN)`,
    and complex characteristic polynomial `det(lam I - J) = (lam + d_1)(lam + d_2)(lam + d_3) - G`;
    (2) Metzler cooperativity (every off-diagonal entry of `atnJacobianAt` is nonnegative on
    `R_>=0^3`);
    (3) exact Routh-Hurwitz identity `H_2 = (d_1 + d_2)(d_2 + d_3)(d_3 + d_1) + G > 0` and
    non-existence of pure imaginary Hopf roots (`P(i omega) != 0` for all `omega != 0`);
    (4) exact chain-rule identity `Gamma = Psi'(A*)`;
    (5) full complex Hurwitz stability (`Gamma < 1 -> forall lam : C, P(lam) = 0 -> lam.re < 0`),
    exact saddle-node root at `Gamma = 1`, and unstable positive real eigenvalue for `Gamma > 1`;
    (6) complete stability classification of the concrete bistable witness (LRS & HRS strictly
    Hurwitz-stable in `C`, intermediate saddle unstable with a positive real eigenvalue). -/
theorem solution_atn_jacobian_routh_hurwitz_and_metzler :
    (∀ d1 d2 d3 gNA gAT gTN : ℝ,
      Matrix.trace (atnJacobian d1 d2 d3 gNA gAT gTN) = -(d1 + d2 + d3) ∧
      Matrix.det (atnJacobian d1 d2 d3 gNA gAT gTN) = -(d1 * d2 * d3 - gNA * gAT * gTN) ∧
      ∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (atnJacobian d1 d2 d3 gNA gAT gTN).map Complex.ofReal) =
          atnCharPoly d1 d2 d3 (gNA * gAT * gTN) lam) ∧
    (∀ (p : ATNParams) (A T N : ℝ), 0 ≤ A → 0 ≤ T → 0 ≤ N →
      ∀ i j : Fin 3, i ≠ j → 0 ≤ atnJacobianAt p A T N i j) ∧
    (∀ d1 d2 d3 G : ℝ, 0 < d1 → 0 < d2 → 0 < d3 → 0 ≤ G →
      0 < atnRH_c2 d1 d2 d3 ∧
      0 < atnRH_c1 d1 d2 d3 ∧
      atnRH_H2 d1 d2 d3 G = (d1 + d2) * (d2 + d3) * (d3 + d1) + G ∧
      0 < atnRH_H2 d1 d2 d3 G ∧
      (∀ ω : ℝ, ω ≠ 0 → atnCharPoly d1 d2 d3 G (Complex.I * (ω : ℂ)) ≠ 0)) ∧
    (∀ (p : ATNParams) (A : ℝ),
      atnLoopGain p.kdA p.kdT (p.kr * p.r)
        (p.kNA * hillDeriv p.alpha p.KMN (phiN p (phiT p A)))
        (p.kAT * hillDeriv p.beta p.KMA A)
        (p.kTN * hillDeriv p.gamma p.KMT (phiT p A)) = psiDeriv p A) ∧
    (∀ d1 d2 d3 G : ℝ, 0 < d1 → 0 < d2 → 0 < d3 → 0 ≤ G →
      (G < d1 * d2 * d3 → ∀ lam : ℂ, atnCharPoly d1 d2 d3 G lam = 0 → lam.re < 0) ∧
      (G = d1 * d2 * d3 →
        atnCharPoly d1 d2 d3 G 0 = 0 ∧
        ∀ lam : ℂ, lam ≠ 0 → atnCharPoly d1 d2 d3 G lam = 0 → lam.re < 0) ∧
      (d1 * d2 * d3 < G →
        ∃ lam : ℝ, 0 < lam ∧ atnCharPolyReal d1 d2 d3 G lam = 0 ∧
          atnCharPoly d1 d2 d3 G (lam : ℂ) = 0)) ∧
    (∃ A_LRS A_mid A_HRS : ℝ,
      A_LRS < A_mid ∧ A_mid < A_HRS ∧
      (∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (atnJacobianAt witnessBistableATN A_LRS
              (phiT witnessBistableATN A_LRS)
              (phiN witnessBistableATN (phiT witnessBistableATN A_LRS))).map Complex.ofReal) = 0 →
        lam.re < 0) ∧
      (∃ lam_u : ℝ, 0 < lam_u ∧
        Matrix.det ((lam_u : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (atnJacobianAt witnessBistableATN A_mid
              (phiT witnessBistableATN A_mid)
              (phiN witnessBistableATN (phiT witnessBistableATN A_mid))).map Complex.ofReal) = 0) ∧
      (∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (atnJacobianAt witnessBistableATN A_HRS
              (phiT witnessBistableATN A_HRS)
              (phiN witnessBistableATN (phiT witnessBistableATN A_HRS))).map Complex.ofReal) = 0 →
        lam.re < 0)) := by
  have hdet_eq : ∀ d1 d2 d3 gNA gAT gTN : ℝ, ∀ lam : ℂ,
      Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          (atnJacobian d1 d2 d3 gNA gAT gTN).map Complex.ofReal) =
        atnCharPoly d1 d2 d3 (gNA * gAT * gTN) lam := by
    intro d1 d2 d3 gNA gAT gTN lam
    rw [Matrix.det_fin_three]
    unfold atnJacobian atnCharPoly
    simp [Matrix.map]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d1 d2 d3 gNA gAT gTN
    refine ⟨?_, ?_, hdet_eq d1 d2 d3 gNA gAT gTN⟩
    · simp [Matrix.trace, Matrix.diag, atnJacobian, Fin.sum_univ_three]
      ring
    · rw [Matrix.det_fin_three]
      unfold atnJacobian
      simp
      ring
  · intro p A T N hA hT hN i j hne
    unfold atnJacobianAt atnJacobian
    have h1 : 0 ≤ p.kNA * hillDeriv p.alpha p.KMN N :=
      mul_nonneg (le_of_lt p.kNA_pos) (hillDeriv_nonneg p.alpha p.KMN_pos hN)
    have h2 : 0 ≤ p.kAT * hillDeriv p.beta p.KMA A :=
      mul_nonneg (le_of_lt p.kAT_pos) (hillDeriv_nonneg p.beta p.KMA_pos hA)
    have h3 : 0 ≤ p.kTN * hillDeriv p.gamma p.KMT T :=
      mul_nonneg (le_of_lt p.kTN_pos) (hillDeriv_nonneg p.gamma p.KMT_pos hT)
    fin_cases i <;> fin_cases j <;> simp_all
  · intro d1 d2 d3 G hd1 hd2 hd3 hG
    have hH2_eq : atnRH_H2 d1 d2 d3 G = (d1 + d2) * (d2 + d3) * (d3 + d1) + G := by
      unfold atnRH_H2 atnRH_c2 atnRH_c1 atnRH_c0; ring
    refine ⟨by unfold atnRH_c2; linarith, by unfold atnRH_c1; positivity, hH2_eq,
      by rw [hH2_eq]; positivity, ?_⟩
    intro ω hω hzero
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    unfold atnCharPoly at hre him
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_im, Complex.add_im,
      Complex.sub_im, Complex.zero_re, Complex.zero_im, zero_mul, one_mul, mul_zero,
      sub_zero, add_zero, zero_add] at hre him
    have him_fac : ω * ((d1 * d2 + d2 * d3 + d3 * d1) - ω ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp him_fac with h0 | hsq
    · exact hω h0
    · have hω2 : ω ^ 2 = d1 * d2 + d2 * d3 + d3 * d1 := by linarith
      have hre_val :
          d1 * d2 * d3 - G - (d1 + d2 + d3) * ω ^ 2 =
            -((d1 + d2) * (d2 + d3) * (d3 + d1) + G) := by
        rw [hω2]; ring
      have hpos : 0 < (d1 + d2) * (d2 + d3) * (d3 + d1) + G := by positivity
      linarith
  · intro p A
    unfold atnLoopGain psiDeriv
    have h1 : p.kdA ≠ 0 := ne_of_gt p.kdA_pos
    have h2 : p.kdT ≠ 0 := ne_of_gt p.kdT_pos
    have h3 : p.kr * p.r ≠ 0 := ne_of_gt (mul_pos p.kr_pos p.r_pos)
    field_simp [h1, h2, h3]
  · intro d1 d2 d3 G hd1 hd2 hd3 hG
    refine ⟨fun hlt => atnCharPoly_hurwitz_of_lt hd1 hd2 hd3 hG hlt, ?_, ?_⟩
    · rintro rfl
      refine ⟨by unfold atnCharPoly; push_cast; ring,
        atnCharPoly_saddle_node_nonzero_re_neg hd1 hd2 hd3⟩
    · intro hgt
      obtain ⟨lam, hlam_pos, hroot⟩ := atnCharPoly_exists_pos_root_of_gt hd1 hd2 hd3 hgt
      refine ⟨lam, hlam_pos, hroot, ?_⟩
      unfold atnCharPoly
      unfold atnCharPolyReal at hroot
      exact_mod_cast hroot
  · obtain ⟨⟨A_LRS, hLRS_mem, _, hLRS_d⟩,
            ⟨A_mid, hmid_mem, _, hmid_d⟩,
            ⟨A_HRS, hHRS_mem, _, hHRS_d⟩⟩ := witnessBistable_bounds_and_equilibria
    refine ⟨A_LRS, A_mid, A_HRS, by linarith [hLRS_mem.2, hmid_mem.1],
      by linarith [hmid_mem.2, hHRS_mem.1], ?_, ?_, ?_⟩
    · intro lam hzero
      unfold atnJacobianAt at hzero
      rw [hdet_eq] at hzero
      have hG0 : 0 ≤
          (witnessBistableATN.kNA * hillDeriv witnessBistableATN.alpha witnessBistableATN.KMN
              (phiN witnessBistableATN (phiT witnessBistableATN A_LRS))) *
          (witnessBistableATN.kAT * hillDeriv witnessBistableATN.beta witnessBistableATN.KMA A_LRS) *
          (witnessBistableATN.kTN * hillDeriv witnessBistableATN.gamma witnessBistableATN.KMT
              (phiT witnessBistableATN A_LRS)) := by
        have hA0 : 0 ≤ A_LRS := by linarith [hLRS_mem.1]
        have h1 := hillDeriv_nonneg witnessBistableATN.alpha witnessBistableATN.KMN_pos
          (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN hA0)))
        have h2 := hillDeriv_nonneg witnessBistableATN.beta witnessBistableATN.KMA_pos hA0
        have h3 := hillDeriv_nonneg witnessBistableATN.gamma witnessBistableATN.KMT_pos
          (le_of_lt (phiT_pos witnessBistableATN hA0))
        have := witnessBistableATN.kNA_pos
        have := witnessBistableATN.kAT_pos
        have := witnessBistableATN.kTN_pos
        positivity
      have hGlt :
          (witnessBistableATN.kNA * hillDeriv witnessBistableATN.alpha witnessBistableATN.KMN
              (phiN witnessBistableATN (phiT witnessBistableATN A_LRS))) *
          (witnessBistableATN.kAT * hillDeriv witnessBistableATN.beta witnessBistableATN.KMA A_LRS) *
          (witnessBistableATN.kTN * hillDeriv witnessBistableATN.gamma witnessBistableATN.KMT
              (phiT witnessBistableATN A_LRS)) <
          witnessBistableATN.kdA * witnessBistableATN.kdT *
            (witnessBistableATN.kr * witnessBistableATN.r) := by
        unfold psiDeriv at hLRS_d
        have hkdA : witnessBistableATN.kdA = 1 := rfl
        have hkdT : witnessBistableATN.kdT = 1 := rfl
        have hkr : witnessBistableATN.kr = 1 := rfl
        have hr : witnessBistableATN.r = 1 := rfl
        rw [hkdA, hkdT, hkr, hr] at hLRS_d ⊢
        linarith
      exact atnCharPoly_hurwitz_of_lt witnessBistableATN.kdA_pos witnessBistableATN.kdT_pos
        (mul_pos witnessBistableATN.kr_pos witnessBistableATN.r_pos) hG0 hGlt lam hzero
    · have hGgt :
          witnessBistableATN.kdA * witnessBistableATN.kdT *
            (witnessBistableATN.kr * witnessBistableATN.r) <
          (witnessBistableATN.kNA * hillDeriv witnessBistableATN.alpha witnessBistableATN.KMN
              (phiN witnessBistableATN (phiT witnessBistableATN A_mid))) *
          (witnessBistableATN.kAT * hillDeriv witnessBistableATN.beta witnessBistableATN.KMA A_mid) *
          (witnessBistableATN.kTN * hillDeriv witnessBistableATN.gamma witnessBistableATN.KMT
              (phiT witnessBistableATN A_mid)) := by
        unfold psiDeriv at hmid_d
        have hkdA : witnessBistableATN.kdA = 1 := rfl
        have hkdT : witnessBistableATN.kdT = 1 := rfl
        have hkr : witnessBistableATN.kr = 1 := rfl
        have hr : witnessBistableATN.r = 1 := rfl
        rw [hkdA, hkdT, hkr, hr] at hmid_d ⊢
        linarith
      obtain ⟨lam_u, hpos, hroot⟩ :=
        atnCharPoly_exists_pos_root_of_gt witnessBistableATN.kdA_pos witnessBistableATN.kdT_pos
          (mul_pos witnessBistableATN.kr_pos witnessBistableATN.r_pos) hGgt
      refine ⟨lam_u, hpos, ?_⟩
      unfold atnJacobianAt
      rw [hdet_eq]
      unfold atnCharPoly
      unfold atnCharPolyReal at hroot
      exact_mod_cast hroot
    · intro lam hzero
      unfold atnJacobianAt at hzero
      rw [hdet_eq] at hzero
      have hG0 : 0 ≤
          (witnessBistableATN.kNA * hillDeriv witnessBistableATN.alpha witnessBistableATN.KMN
              (phiN witnessBistableATN (phiT witnessBistableATN A_HRS))) *
          (witnessBistableATN.kAT * hillDeriv witnessBistableATN.beta witnessBistableATN.KMA A_HRS) *
          (witnessBistableATN.kTN * hillDeriv witnessBistableATN.gamma witnessBistableATN.KMT
              (phiT witnessBistableATN A_HRS)) := by
        have hA0 : 0 ≤ A_HRS := by linarith [hHRS_mem.1]
        have h1 := hillDeriv_nonneg witnessBistableATN.alpha witnessBistableATN.KMN_pos
          (le_of_lt (phiN_pos witnessBistableATN (phiT_pos witnessBistableATN hA0)))
        have h2 := hillDeriv_nonneg witnessBistableATN.beta witnessBistableATN.KMA_pos hA0
        have h3 := hillDeriv_nonneg witnessBistableATN.gamma witnessBistableATN.KMT_pos
          (le_of_lt (phiT_pos witnessBistableATN hA0))
        have := witnessBistableATN.kNA_pos
        have := witnessBistableATN.kAT_pos
        have := witnessBistableATN.kTN_pos
        positivity
      have hGlt :
          (witnessBistableATN.kNA * hillDeriv witnessBistableATN.alpha witnessBistableATN.KMN
              (phiN witnessBistableATN (phiT witnessBistableATN A_HRS))) *
          (witnessBistableATN.kAT * hillDeriv witnessBistableATN.beta witnessBistableATN.KMA A_HRS) *
          (witnessBistableATN.kTN * hillDeriv witnessBistableATN.gamma witnessBistableATN.KMT
              (phiT witnessBistableATN A_HRS)) <
          witnessBistableATN.kdA * witnessBistableATN.kdT *
            (witnessBistableATN.kr * witnessBistableATN.r) := by
        unfold psiDeriv at hHRS_d
        have hkdA : witnessBistableATN.kdA = 1 := rfl
        have hkdT : witnessBistableATN.kdT = 1 := rfl
        have hkr : witnessBistableATN.kr = 1 := rfl
        have hr : witnessBistableATN.r = 1 := rfl
        rw [hkdA, hkdT, hkr, hr] at hHRS_d ⊢
        linarith
      exact atnCharPoly_hurwitz_of_lt witnessBistableATN.kdA_pos witnessBistableATN.kdT_pos
        (mul_pos witnessBistableATN.kr_pos witnessBistableATN.r_pos) hG0 hGlt lam hzero

/-! ### Theorem Suite 4: Connectome Laplacian, Fickian Diffusion vs. Erratum 1 & Erratum 3 -/

private lemma graphLaplacian_mulVec_eq {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → ℝ) (i : Fin N) :
    (graphLaplacian W).mulVec x i = ∑ j : Fin N, W i j * (x i - x j) := by
  unfold graphLaplacian nodeDegree
  rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma laplacianQuadForm_eq_dirichlet {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (hSym : Wᵀ = W) (x : Fin N → ℝ) :
    laplacianQuadForm W x = dirichletEnergy W x := by
  unfold laplacianQuadForm dirichletEnergy
  have h1 : ∀ i : Fin N, x i * (graphLaplacian W).mulVec x i =
      ∑ j : Fin N, W i j * x i * (x i - x j) := by
    intro i
    rw [graphLaplacian_mulVec_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h1]
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, W i j * x i * (x i - x j) =
        ∑ i : Fin N, ∑ j : Fin N, W i j * x j * (x j - x i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : W j i = W i j := by
      have := congrFun (congrFun hSym i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]
  have hsum :
      2 * (∑ i : Fin N, ∑ j : Fin N, W i j * x i * (x i - x j)) =
        ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 := by
    calc
      2 * (∑ i : Fin N, ∑ j : Fin N, W i j * x i * (x i - x j))
          = (∑ i : Fin N, ∑ j : Fin N, W i j * x i * (x i - x j)) +
            (∑ i : Fin N, ∑ j : Fin N, W i j * x j * (x j - x i)) := by
            rw [← hswap]; ring
      _ = ∑ i : Fin N, ∑ j : Fin N,
            (W i j * x i * (x i - x j) + W i j * x j * (x j - x i)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
  linarith

/-- **Suite 4 (`pp. 7-8, 11`, `Eq. 1`, `Fig. 2D & 2H`)**:
    Formalizes the structural connectome Laplacian `L = D - W` (`W = (1/2)(W_0 + W_0^T)`) and
    proves **Verbatim Erratum 1** and **Verbatim Erratum 3**:
    (1) `W` and `L` are symmetric, `L 1 = 0`, `1^T L x = 0` (mass conservation), and `x^T L x =
    (1/2) sum_{i,j} W_{ij} (x_i - x_j)^2 >= 0` (strictly positive across any non-constant edge);
    (2) **Repaired Fickian diffusion (`-d L x`)**: exact Dirichlet energy dissipation `-d E(x) <= 0`,
    nonnegativity/Metzler influx at zero-burden nodes, exact eigenmode decay `exp(-d lam_2 t)` with
    relaxation timescale `1 / (d lam_2)` (missing factor `d` in p. 11's `1 / lam_2`), and absence of
    diffusion-driven Turing instability (`Gamma_k <= Gamma_0`);
    (3) **Verbatim Erratum 1 (`+d L x` in Eq. 1)**: anti-diffusion energy growth `+d E(x) > 0`,
    negative-concentration violation at zero-burden nodes adjacent to pathology, and exponential
    blow-up `exp((2 d - k_d) t)` on the 2-node edge witness whenever `d > k_d / 2`;
    (4) **Verbatim Erratum 3 (p. 7 row-normalization + symmetrization)**: exact degree formula
    `D_{ii} = (1 + c_i) / 2`, preserved total/mean degree `sum_i D_{ii} = N`, characterization
    `D_{ii} = 1 <-> c_i = 1`, and concrete 3-node star counterexample with hub degree `3/2 > 1`
    refuting probability normalization of symmetrized regional degree. -/
theorem solution_connectome_laplacian_erratum1_and_erratum3 :
    (∀ {N : ℕ} (W0 : Matrix (Fin N) (Fin N) ℝ), (∀ i j, 0 ≤ W0 i j) →
      let W := symmetrizeConn W0
      Wᵀ = W ∧
      (∀ i j, 0 ≤ W i j) ∧
      (graphLaplacian W)ᵀ = graphLaplacian W ∧
      (∀ c : ℝ, (graphLaplacian W).mulVec (fun _ => c) = 0) ∧
      (∀ x : Fin N → ℝ, ∑ i : Fin N, (graphLaplacian W).mulVec x i = 0) ∧
      (∀ x : Fin N → ℝ,
        laplacianQuadForm W x = dirichletEnergy W x ∧ 0 ≤ dirichletEnergy W x) ∧
      (∀ x : Fin N → ℝ, (∃ i j, 0 < W i j ∧ x i ≠ x j) → 0 < dirichletEnergy W x)) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (d : ℝ) (x : Fin N → ℝ),
      Wᵀ = W → (∀ i j, 0 ≤ W i j) → 0 < d →
      (∑ i : Fin N, x i * fickianDiffusionRhs W d x i = -d * dirichletEnergy W x ∧
        ∑ i : Fin N, x i * fickianDiffusionRhs W d x i ≤ 0) ∧
      (∑ i : Fin N, x i * verbatimDiffusionRhs W d x i = d * dirichletEnergy W x ∧
        ((∃ i j, 0 < W i j ∧ x i ≠ x j) →
          0 < ∑ i : Fin N, x i * verbatimDiffusionRhs W d x i)) ∧
      (∀ i : Fin N, (∀ j, 0 ≤ x j) → x i = 0 →
        fickianDiffusionRhs W d x i = d * ∑ j : Fin N, W i j * x j ∧
        0 ≤ fickianDiffusionRhs W d x i ∧
        verbatimDiffusionRhs W d x i = -(d * ∑ j : Fin N, W i j * x j) ∧
        ((∃ j, 0 < W i j ∧ 0 < x j) →
          0 < fickianDiffusionRhs W d x i ∧ verbatimDiffusionRhs W d x i < 0))) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (d lam2 : ℝ) (v : Fin N → ℝ),
      0 < d → 0 < lam2 → (graphLaplacian W).mulVec v = lam2 • v →
      (∀ t : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s => Real.exp (-d * lam2 * s) * v i)
          (fickianDiffusionRhs W d (fun j => Real.exp (-d * lam2 * t) * v j) i) t) ∧
      (∀ i : Fin N,
        Real.exp (-d * lam2 * relaxationTimeExact d lam2) * v i = v i / Real.exp 1)) ∧
    (∀ d1 d2 d3 gNA gAT gTN dA dT lam : ℝ,
      0 < d1 → 0 < d2 → 0 < d3 → 0 ≤ gNA → 0 ≤ gAT → 0 ≤ gTN →
      0 ≤ dA → 0 ≤ dT → 0 ≤ lam →
      atnLoopGain (d1 + dA * lam) (d2 + dT * lam) d3 gNA gAT gTN ≤
        atnLoopGain d1 d2 d3 gNA gAT gTN) ∧
    (∀ d kd t : ℝ, kd < 2 * d →
      (graphLaplacian twoNodeEdgeW).mulVec twoNodeAntisym = (2 : ℝ) • twoNodeAntisym ∧
      0 < 2 * d - kd ∧
      (∀ i : Fin 2,
        HasDerivAt (fun s => Real.exp ((2 * d - kd) * s) * twoNodeAntisym i)
          (-kd * (Real.exp ((2 * d - kd) * t) * twoNodeAntisym i) +
            verbatimDiffusionRhs twoNodeEdgeW d
              (fun j => Real.exp ((2 * d - kd) * t) * twoNodeAntisym j) i) t)) ∧
    (∀ {N : ℕ} (W0 : Matrix (Fin N) (Fin N) ℝ),
      (∀ i, nodeDegree W0 i = 1) →
      (∀ i, nodeDegree (symmetrizeConn W0) i = (1 + colSum W0 i) / 2) ∧
      (∑ i : Fin N, nodeDegree (symmetrizeConn W0) i = (N : ℝ)) ∧
      ((∀ i j, 0 ≤ W0 i j) → ∀ i, (1 : ℝ) / 2 ≤ nodeDegree (symmetrizeConn W0) i) ∧
      (∀ i, nodeDegree (symmetrizeConn W0) i = 1 ↔ colSum W0 i = 1)) ∧
    (nodeDegree (symmetrizeConn threeNodeStarRowNorm) 0 = (3 : ℝ) / 2 ∧
      (1 : ℝ) < nodeDegree (symmetrizeConn threeNodeStarRowNorm) 0 ∧
      nodeDegree (symmetrizeConn threeNodeStarRowNorm) 1 = (3 : ℝ) / 4 ∧
      nodeDegree (symmetrizeConn threeNodeStarRowNorm) 2 = (3 : ℝ) / 4 ∧
      ∑ i : Fin 3, nodeDegree (symmetrizeConn threeNodeStarRowNorm) i = 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N W0 hW0
    dsimp only
    set W := symmetrizeConn W0
    have hSym : Wᵀ = W := by
      ext i j
      simp [W, symmetrizeConn, add_comm]
    have hNonneg : ∀ i j, 0 ≤ W i j := by
      intro i j
      simp only [W, symmetrizeConn, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      have := hW0 i j; have := hW0 j i; linarith
    have hLSym : (graphLaplacian W)ᵀ = graphLaplacian W := by
      unfold graphLaplacian
      rw [Matrix.transpose_sub, Matrix.diagonal_transpose, hSym]
    have hLconst : ∀ c : ℝ, (graphLaplacian W).mulVec (fun _ => c) = 0 := by
      intro c
      ext i
      rw [graphLaplacian_mulVec_eq]
      simp
    have hMass : ∀ x : Fin N → ℝ, ∑ i : Fin N, (graphLaplacian W).mulVec x i = 0 := by
      intro x
      simp_rw [graphLaplacian_mulVec_eq]
      have hswap :
          ∑ i : Fin N, ∑ j : Fin N, W i j * x i = ∑ i : Fin N, ∑ j : Fin N, W i j * x j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij : W j i = W i j := by
          have := congrFun (congrFun hSym i) j
          simpa [Matrix.transpose_apply] using this
        rw [hij]
      have hsplit :
          ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) =
            (∑ i : Fin N, ∑ j : Fin N, W i j * x i) -
            (∑ i : Fin N, ∑ j : Fin N, W i j * x j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hQuad : ∀ x : Fin N → ℝ,
        laplacianQuadForm W x = dirichletEnergy W x ∧ 0 ≤ dirichletEnergy W x := by
      intro x
      refine ⟨laplacianQuadForm_eq_dirichlet W hSym x, ?_⟩
      unfold dirichletEnergy
      have hsum : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hNonneg i j) (sq_nonneg _)
      linarith
    have hStrict : ∀ x : Fin N → ℝ, (∃ i j, 0 < W i j ∧ x i ≠ x j) → 0 < dirichletEnergy W x := by
      rintro x ⟨i0, j0, hWij, hne⟩
      unfold dirichletEnergy
      have hterm : 0 < W i0 j0 * (x i0 - x j0) ^ 2 :=
        mul_pos hWij (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      have hinner : 0 < ∑ j : Fin N, W i0 j * (x i0 - x j) ^ 2 :=
        Finset.sum_pos' (fun j _ => mul_nonneg (hNonneg i0 j) (sq_nonneg _))
          ⟨j0, Finset.mem_univ j0, hterm⟩
      have houter : 0 < ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 :=
        Finset.sum_pos'
          (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (sq_nonneg _))
          ⟨i0, Finset.mem_univ i0, hinner⟩
      linarith
    exact ⟨hSym, hNonneg, hLSym, hLconst, hMass, hQuad, hStrict⟩
  · intro N W d x hSym hNonneg hd
    have hq : laplacianQuadForm W x = dirichletEnergy W x :=
      laplacianQuadForm_eq_dirichlet W hSym x
    have hE0 : 0 ≤ dirichletEnergy W x := by
      unfold dirichletEnergy
      have hsum : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hNonneg i j) (sq_nonneg _)
      linarith
    have hfick_sum : ∑ i : Fin N, x i * fickianDiffusionRhs W d x i = -d * dirichletEnergy W x := by
      rw [← hq]
      unfold fickianDiffusionRhs laplacianQuadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hverb_sum : ∑ i : Fin N, x i * verbatimDiffusionRhs W d x i = d * dirichletEnergy W x := by
      rw [← hq]
      unfold verbatimDiffusionRhs laplacianQuadForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    refine ⟨⟨hfick_sum, by nlinarith⟩, ⟨hverb_sum, ?_⟩, ?_⟩
    · rintro ⟨i0, j0, hWij, hne⟩
      rw [hverb_sum]
      have hEpos : 0 < dirichletEnergy W x := by
        unfold dirichletEnergy
        have hterm : 0 < W i0 j0 * (x i0 - x j0) ^ 2 :=
          mul_pos hWij (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
        have hinner : 0 < ∑ j : Fin N, W i0 j * (x i0 - x j) ^ 2 :=
          Finset.sum_pos' (fun j _ => mul_nonneg (hNonneg i0 j) (sq_nonneg _))
            ⟨j0, Finset.mem_univ j0, hterm⟩
        have houter : 0 < ∑ i : Fin N, ∑ j : Fin N, W i j * (x i - x j) ^ 2 :=
          Finset.sum_pos'
            (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (sq_nonneg _))
            ⟨i0, Finset.mem_univ i0, hinner⟩
        linarith
      exact mul_pos hd hEpos
    · intro i hx_all hxi0
      have hLxi : (graphLaplacian W).mulVec x i = -(∑ j : Fin N, W i j * x j) := by
        rw [graphLaplacian_mulVec_eq, hxi0]
        simp_rw [zero_sub, mul_neg, Finset.sum_neg_distrib]
      have hfick : fickianDiffusionRhs W d x i = d * ∑ j : Fin N, W i j * x j := by
        unfold fickianDiffusionRhs; rw [hLxi]; ring
      have hverb : verbatimDiffusionRhs W d x i = -(d * ∑ j : Fin N, W i j * x j) := by
        unfold verbatimDiffusionRhs; rw [hLxi]; ring
      have hsum_nonneg : 0 ≤ ∑ j : Fin N, W i j * x j :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hNonneg i j) (hx_all j)
      refine ⟨hfick, by rw [hfick]; exact mul_nonneg (le_of_lt hd) hsum_nonneg, hverb, ?_⟩
      rintro ⟨j0, hWij, hxj0⟩
      have hsum_pos : 0 < ∑ j : Fin N, W i j * x j :=
        Finset.sum_pos' (fun j _ => mul_nonneg (hNonneg i j) (hx_all j))
          ⟨j0, Finset.mem_univ j0, mul_pos hWij hxj0⟩
      rw [hfick, hverb]
      exact ⟨mul_pos hd hsum_pos, by nlinarith⟩
  · intro N W d lam2 v hd hlam2 heig
    refine ⟨?_, ?_⟩
    · intro t i
      have hderiv :
          HasDerivAt (fun s : ℝ => Real.exp (-d * lam2 * s) * v i)
            ((Real.exp (-d * lam2 * t) * (-d * lam2 * 1)) * v i) t :=
        (((hasDerivAt_id t).const_mul (-d * lam2)).exp).mul_const (v i)
      refine hderiv.congr_deriv ?_
      unfold fickianDiffusionRhs
      have hmul :
          (graphLaplacian W).mulVec (fun j => Real.exp (-d * lam2 * t) * v j) =
            (Real.exp (-d * lam2 * t) * lam2) • v := by
        have h1 : (fun j => Real.exp (-d * lam2 * t) * v j) = Real.exp (-d * lam2 * t) • v := rfl
        rw [h1, Matrix.mulVec_smul, heig, smul_smul]
      rw [hmul, Pi.smul_apply, smul_eq_mul]
      ring
    · intro i
      unfold relaxationTimeExact
      have h1 : -d * lam2 * (1 / (d * lam2)) = -1 := by
        field_simp [ne_of_gt hd, ne_of_gt hlam2]
      rw [h1, Real.exp_neg, div_eq_mul_inv, mul_comm]
  · intro d1 d2 d3 gNA gAT gTN dA dT lam hd1 hd2 hd3 hg1 hg2 hg3 hdA hdT hlam
    unfold atnLoopGain
    have hnum : 0 ≤ gNA * gAT * gTN := by positivity
    have hden1 : 0 < d1 * d2 * d3 := by positivity
    have hden2 : d1 * d2 * d3 ≤ (d1 + dA * lam) * (d2 + dT * lam) * d3 := by
      have h1 : d1 ≤ d1 + dA * lam := by nlinarith
      have h2 : d2 ≤ d2 + dT * lam := by nlinarith
      have h12 : d1 * d2 ≤ (d1 + dA * lam) * (d2 + dT * lam) := by nlinarith
      nlinarith
    exact div_le_div_of_nonneg_left hnum hden1 hden2
  · intro d kd t hlt
    have heig : (graphLaplacian twoNodeEdgeW).mulVec twoNodeAntisym = (2 : ℝ) • twoNodeAntisym := by
      ext i
      rw [graphLaplacian_mulVec_eq]
      fin_cases i <;> simp [twoNodeEdgeW, twoNodeAntisym, Fin.sum_univ_two] <;> norm_num
    refine ⟨heig, by linarith, ?_⟩
    intro i
    have hderiv :
        HasDerivAt (fun s : ℝ => Real.exp ((2 * d - kd) * s) * twoNodeAntisym i)
          ((Real.exp ((2 * d - kd) * t) * ((2 * d - kd) * 1)) * twoNodeAntisym i) t :=
      (((hasDerivAt_id t).const_mul (2 * d - kd)).exp).mul_const (twoNodeAntisym i)
    refine hderiv.congr_deriv ?_
    unfold verbatimDiffusionRhs
    have hmul :
        (graphLaplacian twoNodeEdgeW).mulVec
            (fun j => Real.exp ((2 * d - kd) * t) * twoNodeAntisym j) =
          (Real.exp ((2 * d - kd) * t) * 2) • twoNodeAntisym := by
      have h1 : (fun j => Real.exp ((2 * d - kd) * t) * twoNodeAntisym j) =
          Real.exp ((2 * d - kd) * t) • twoNodeAntisym := rfl
      rw [h1, Matrix.mulVec_smul, heig, smul_smul]
    rw [hmul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro N W0 hrow
    have hdeg : ∀ i : Fin N, nodeDegree (symmetrizeConn W0) i = (1 + colSum W0 i) / 2 := by
      intro i
      unfold nodeDegree symmetrizeConn colSum
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hr : ∑ j : Fin N, W0 i j = 1 := hrow i
      rw [hr]
      ring
    refine ⟨hdeg, ?_, ?_, ?_⟩
    · simp_rw [hdeg]
      have hcol : ∑ i : Fin N, colSum W0 i = (N : ℝ) := by
        unfold colSum
        rw [Finset.sum_comm]
        have : ∀ j : Fin N, ∑ i : Fin N, W0 j i = 1 := hrow
        simp_rw [this]
        simp
      have hsum :
          ∑ i : Fin N, (1 + colSum W0 i) / 2 =
            ((∑ _i : Fin N, (1 : ℝ)) + ∑ i : Fin N, colSum W0 i) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hsum, hcol]
      simp
    · intro hnonneg i
      rw [hdeg i]
      have hcol : 0 ≤ colSum W0 i := Finset.sum_nonneg fun j _ => hnonneg j i
      linarith
    · intro i
      rw [hdeg i]
      constructor <;> intro h <;> linarith
  · have hstar0 : nodeDegree (symmetrizeConn threeNodeStarRowNorm) 0 = (3 : ℝ) / 2 := by
      unfold nodeDegree symmetrizeConn
      simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      simp [threeNodeStarRowNorm]; norm_num
    have hstar1 : nodeDegree (symmetrizeConn threeNodeStarRowNorm) 1 = (3 : ℝ) / 4 := by
      unfold nodeDegree symmetrizeConn
      simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      simp [threeNodeStarRowNorm]; norm_num
    have hstar2 : nodeDegree (symmetrizeConn threeNodeStarRowNorm) 2 = (3 : ℝ) / 4 := by
      unfold nodeDegree symmetrizeConn
      simp only [Fin.sum_univ_three, Matrix.smul_apply, Matrix.add_apply,
        Matrix.transpose_apply, smul_eq_mul]
      simp [threeNodeStarRowNorm]; norm_num
    refine ⟨hstar0, by linarith, hstar1, hstar2, ?_⟩
    rw [Fin.sum_univ_three, hstar0, hstar1, hstar2]
    norm_num

/-! ### Theorem Suite 5: Verbatim Erratum 2 (Lyapunov "iff" Refutation) & Erratum 4 (Eq. 1 Audit) -/

/-- **Suite 5 (`pp. 8-9`, `Eq. 1`)**:
    Proves **Verbatim Erratum 2** and **Verbatim Erratum 4**:
    (1) **Erratum 2a (Nonlinear globally asymptotically stable counterexample `x' = -x^3`)**:
    `f(0) = 0` and `f'(0) = 0` (`Re(lambda) = 0`, NOT negative!), yet `cubicFlow x0 t` solves
    `x' = -x^3` for all `t >= 0` with `|x(t)| <= |x0|` (Lyapunov stability), strict Lyapunov decay
    `d/dt ((1/2) x^2) = -x^4`, and uniform global attraction `|x(t)| < eps` for `t > 1 / (2 eps^2)`.
    (2) **Erratum 2b (Linear 2D harmonic oscillator counterexample)**:
    characteristic polynomial `lam^2 + 1` has purely imaginary roots `±i` (`Re = 0`, NOT negative!),
    yet the exact flow preserves Euclidean radius `x(t)^2 + y(t)^2 = x0^2 + y0^2` (Lyapunov stable).
    (3) **Erratum 2c (Intrinsic diffusion consensus mode)**:
    pure Fickian diffusion `-d L x` on `twoNodeEdgeW` has zero eigenvalue `lam_1 = 0` on consensus
    equilibria `c 1`, yet Dirichlet energy is monotonically non-increasing.
    (4) **Erratum 4 (Eq. 1 type/well-posedness audit on `page-08.png`)**:
    strict discrepancy between scalar dot product `r . x` (printed in Eq. 1c) and required
    componentwise Hadamard product `(r odot x)_i`, plus non-existence of any finite neurodegeneration
    equilibrium when regional resilience vanishes (`k_r r_i = 0`, `x_{T,i} > 0`). -/
theorem solution_lyapunov_iff_erratum2_and_eq1_erratum4 :
    (cubicRhs 0 = 0 ∧
      HasDerivAt cubicRhs 0 0 ∧
      (∀ x0 : ℝ, cubicFlow x0 0 = x0) ∧
      (∀ x0 t : ℝ, 0 ≤ t →
        HasDerivAt (cubicFlow x0) (cubicRhs (cubicFlow x0 t)) t ∧
        |cubicFlow x0 t| ≤ |x0| ∧
        HasDerivAt (fun s => cubicLyapunov (cubicFlow x0 s)) (-(cubicFlow x0 t) ^ 4) t) ∧
      (∀ x0 ε t : ℝ, 0 < ε → 1 / (2 * ε ^ 2) < t → |cubicFlow x0 t| < ε)) ∧
    ((∀ lam : ℂ,
        Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - oscMatrix.map Complex.ofReal) =
          oscCharPoly lam) ∧
      oscCharPoly Complex.I = 0 ∧ (Complex.I).re = 0 ∧
      oscCharPoly (-Complex.I) = 0 ∧ (-Complex.I).re = 0 ∧
      (∀ x0 y0 t : ℝ,
        oscFlowX x0 y0 0 = x0 ∧
        oscFlowY x0 y0 0 = y0 ∧
        HasDerivAt (oscFlowX x0 y0) (oscFlowY x0 y0 t) t ∧
        HasDerivAt (oscFlowY x0 y0) (-(oscFlowX x0 y0 t)) t ∧
        (oscFlowX x0 y0 t) ^ 2 + (oscFlowY x0 y0 t) ^ 2 = x0 ^ 2 + y0 ^ 2)) ∧
    (∀ d c : ℝ, 0 < d →
      fickianDiffusionRhs twoNodeEdgeW d (fun _ => c) = 0 ∧
      dirichletEnergy twoNodeEdgeW (fun _ => c) = 0) ∧
    (∀ {N : ℕ} (r x : Fin N → ℝ), 2 ≤ N → (∀ i, 0 < r i) → (∀ i, 0 < x i) →
      ∀ i : Fin N, hadamardProd r x i < dotProd r x) ∧
    (∀ (kTN KMT T : ℝ) (gamma : ℕ), 0 < kTN → 0 < KMT → 0 < T →
      0 < atnRhsNZeroRes kTN KMT gamma T ∧ atnRhsNZeroRes kTN KMT gamma T ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by unfold cubicRhs; ring, ?_, ?_, ?_, ?_⟩
    · have h := (hasDerivAt_pow 3 (0 : ℝ)).neg
      refine h.congr_deriv ?_
      simp
    · intro x0
      unfold cubicFlow
      simp
    · intro x0 t ht
      have harg_pos : 0 < 1 + 2 * x0 ^ 2 * t := by positivity
      have harg_ne : 1 + 2 * x0 ^ 2 * t ≠ 0 := ne_of_gt harg_pos
      have hsq_pos : 0 < Real.sqrt (1 + 2 * x0 ^ 2 * t) := Real.sqrt_pos.mpr harg_pos
      have hsq_ne : Real.sqrt (1 + 2 * x0 ^ 2 * t) ≠ 0 := ne_of_gt hsq_pos
      have hlin : HasDerivAt (fun s : ℝ => 1 + 2 * x0 ^ 2 * s) (0 + 2 * x0 ^ 2 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * x0 ^ 2))
      have hsqrt_d :
          HasDerivAt (fun s : ℝ => Real.sqrt (1 + 2 * x0 ^ 2 * s))
            ((0 + 2 * x0 ^ 2 * 1) / (2 * Real.sqrt (1 + 2 * x0 ^ 2 * t))) t := by
        have hrpow := hlin.rpow_const (p := (1 : ℝ) / 2) (Or.inl harg_ne)
        have hfun : (fun s : ℝ => (1 + 2 * x0 ^ 2 * s) ^ ((1 : ℝ) / 2)) =
            (fun s : ℝ => Real.sqrt (1 + 2 * x0 ^ 2 * s)) := by
          ext s; exact (Real.sqrt_eq_rpow _).symm
        rw [hfun] at hrpow
        refine hrpow.congr_deriv ?_
        have hneg : (1 + 2 * x0 ^ 2 * t) ^ ((1 : ℝ) / 2 - 1) =
            (Real.sqrt (1 + 2 * x0 ^ 2 * t))⁻¹ := by
          have hexp : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
          rw [hexp, Real.rpow_neg (le_of_lt harg_pos), ← Real.sqrt_eq_rpow]
        rw [hneg]
        field_simp [hsq_ne]
      have hflow_d : HasDerivAt (cubicFlow x0) (cubicRhs (cubicFlow x0 t)) t := by
        have hdiv := (hasDerivAt_const t x0).div hsqrt_d hsq_ne
        refine hdiv.congr_deriv ?_
        unfold cubicRhs cubicFlow
        have hsq2 : (Real.sqrt (1 + 2 * x0 ^ 2 * t)) ^ 2 = 1 + 2 * x0 ^ 2 * t :=
          Real.sq_sqrt (le_of_lt harg_pos)
        field_simp [hsq_ne]
        nlinarith
      have habs : |cubicFlow x0 t| ≤ |x0| := by
        unfold cubicFlow
        rw [abs_div, abs_of_pos hsq_pos]
        have hge1 : 1 ≤ Real.sqrt (1 + 2 * x0 ^ 2 * t) := by
          have h2t : 0 ≤ 2 * x0 ^ 2 * t := by positivity
          calc
            (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (1 + 2 * x0 ^ 2 * t) := Real.sqrt_le_sqrt (by linarith)
        exact div_le_self (abs_nonneg x0) hge1
      have hV_d : HasDerivAt (fun s => cubicLyapunov (cubicFlow x0 s)) (-(cubicFlow x0 t) ^ 4) t := by
        have hsq := hflow_d.pow 2
        have hmul := hsq.const_mul ((1 : ℝ) / 2)
        refine hmul.congr_deriv ?_
        unfold cubicRhs
        ring
      exact ⟨hflow_d, habs, hV_d⟩
    · intro x0 ε t hε ht
      have ht_pos : 0 < t := lt_trans (by positivity) ht
      have harg_pos : 0 < 1 + 2 * x0 ^ 2 * t := by positivity
      have hsq_pos : 0 < Real.sqrt (1 + 2 * x0 ^ 2 * t) := Real.sqrt_pos.mpr harg_pos
      unfold cubicFlow
      rw [abs_div, abs_of_pos hsq_pos, div_lt_iff₀ hsq_pos]
      have h1 : 0 ≤ |x0| := abs_nonneg x0
      have h2 : 0 ≤ ε * Real.sqrt (1 + 2 * x0 ^ 2 * t) := by positivity
      rw [← sq_lt_sq₀ h1 h2, sq_abs, mul_pow, Real.sq_sqrt (le_of_lt harg_pos)]
      have h2eps : 1 < 2 * ε ^ 2 * t := by
        have hden : 0 < 2 * ε ^ 2 := by positivity
        exact (div_lt_iff₀ hden).mp ht |> fun h => by linarith
      have hx0sq : 0 ≤ x0 ^ 2 := sq_nonneg x0
      nlinarith
  · refine ⟨?_, by unfold oscCharPoly; simp, by simp, by unfold oscCharPoly; simp, by simp, ?_⟩
    · intro lam
      rw [Matrix.det_fin_two]
      unfold oscMatrix oscCharPoly
      simp [Matrix.map]
      ring
    · intro x0 y0 t
      refine ⟨by unfold oscFlowX; simp, by unfold oscFlowY; simp, ?_, ?_, ?_⟩
      · have h1 := (Real.hasDerivAt_cos t).const_mul x0
        have h2 := (Real.hasDerivAt_sin t).const_mul y0
        refine (h1.add h2).congr_deriv ?_
        unfold oscFlowY; ring
      · have h1 := (Real.hasDerivAt_sin t).const_mul (-x0)
        have h2 := (Real.hasDerivAt_cos t).const_mul y0
        refine (h1.add h2).congr_deriv ?_
        unfold oscFlowX; ring
      · unfold oscFlowX oscFlowY
        have htrig := Real.sin_sq_add_cos_sq t
        nlinarith
  · intro d c _hd
    refine ⟨?_, ?_⟩
    · ext i
      unfold fickianDiffusionRhs
      rw [graphLaplacian_mulVec_eq]
      simp
    · unfold dirichletEnergy
      simp
  · intro N r x hN hr hx i
    unfold hadamardProd dotProd
    have hcard : 1 < Fintype.card (Fin N) := by simp; omega
    obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    have hsplit : ∑ k : Fin N, r k * x k = r i * x i + ∑ k ∈ Finset.univ.erase i, r k * x k := by
      rw [Finset.add_sum_erase (f := fun k => r k * x k) (s := Finset.univ) (Finset.mem_univ i)]
    rw [hsplit]
    have hrest : 0 < ∑ k ∈ Finset.univ.erase i, r k * x k :=
      Finset.sum_pos' (fun k _ => le_of_lt (mul_pos (hr k) (hx k)))
        ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, mul_pos (hr j) (hx j)⟩
    linarith
  · intro kTN KMT T gamma hkTN hKMT hT
    have hpos : 0 < atnRhsNZeroRes kTN KMT gamma T := by
      unfold atnRhsNZeroRes
      exact mul_pos hkTN (hillFunc_pos gamma hKMT hT)
    exact ⟨hpos, ne_of_gt hpos⟩

/-! ### Theorem Suite 6: Metabolic Balance, Cognitive Resilience & Diffusion Invariance -/

/-- **Suite 6 (`pp. 11, 21, 23-24`, `Figs. 2 & 8`)**:
    Proves the paper's core biological comparative statics directly from Eq. (1):
    (1) **Metabolic balance monotonicity**: increasing amyloid or tau production (`k_pA`, `k_pT`)
    or decreasing clearance (`k_dA`, `k_dT`) strictly shifts `Psi` upward everywhere on `[0, infty)`
    and pushes equilibria strictly higher;
    (2) **Cognitive resilience attenuation**: increasing regional resilience `r` strictly lowers
    `phiN`, strictly lowers `Psi`, strictly shrinks the neurodegeneration trapping ceiling `N_max`,
    strictly reduces loop gains `coarseMaxLoopGain` and `sharpMaxLoopGain2`, and produces a strictly
    lower equilibrium `(A_2*, T_2*, N_2*) < (A_1*, T_1*, N_1*)`;
    (3) **Therapeutic elimination of HRS**: elevating cognitive reserve from `r = 1`
    (`witnessBistableATN`) to `r = 4` (`witnessHighResilienceATN`) forces `sharpMaxLoopGain2 < 1`,
    eliminating bistability and guaranteeing a unique equilibrium with `N* < 9/40` (strictly below
    the `r = 1` HRS burden `N_HRS* > 1/2`);
    (4) **Exact diffusion-rate invariance of uniform equilibria**: because `L 1 = 0`, every local
    AT[N] equilibrium `(A*, T*, N*)` lifts to an exact uniform network equilibrium `(A* 1, T* 1,
    N* 1)` for all `(d_A, d_T)`, explaining Fig. 8D & 8H's invariance of final risk to diffusion
    rate scaling. -/
theorem solution_metabolic_balance_and_resilience_comparative_statics :
    (∀ (p : ATNParams) (kpA2 : ℝ) (h2 : 0 < kpA2), p.kpA < kpA2 →
      ∀ A : ℝ, 0 ≤ A → psiMap p A < psiMap (p.withProdA kpA2 h2) A) ∧
    (∀ (p : ATNParams) (kdA2 : ℝ) (h2 : 0 < kdA2), kdA2 < p.kdA →
      ∀ A : ℝ, 0 ≤ A → psiMap p A < psiMap (p.withClearA kdA2 h2) A) ∧
    (∀ (p : ATNParams) (kpT2 : ℝ) (h2 : 0 < kpT2), p.kpT < kpT2 →
      ∀ A : ℝ, 0 ≤ A → psiMap p A < psiMap (p.withProdT kpT2 h2) A) ∧
    (∀ (p : ATNParams) (kdT2 : ℝ) (h2 : 0 < kdT2), kdT2 < p.kdT →
      ∀ A : ℝ, 0 ≤ A → psiMap p A < psiMap (p.withClearT kdT2 h2) A) ∧
    (∀ (p : ATNParams) (r2 : ℝ) (h2 : 0 < r2), p.r < r2 →
      let q := p.withResilience r2 h2
      boxNmax q < boxNmax p ∧
      coarseMaxLoopGain q < coarseMaxLoopGain p ∧
      sharpMaxLoopGain2 q < sharpMaxLoopGain2 p ∧
      (∀ T : ℝ, 0 < T → phiN q T < phiN p T) ∧
      (∀ A : ℝ, 0 ≤ A → psiMap q A < psiMap p A) ∧
      (∀ A1 : ℝ, 0 ≤ A1 → psiMap p A1 = A1 →
        ∃ A2 : ℝ, boxAmin q < A2 ∧ A2 < A1 ∧
          isATNEquil q A2 (phiT q A2) (phiN q (phiT q A2)) ∧
          phiT q A2 < phiT p A1 ∧
          phiN q (phiT q A2) < phiN p (phiT p A1))) ∧
    (∀ (p : ATNParams) (kpA2 : ℝ) (h2 : 0 < kpA2), p.kpA < kpA2 →
      let q := p.withProdA kpA2 h2
      ∀ A1 : ℝ, 0 ≤ A1 → psiMap p A1 = A1 →
        ∃ A2 : ℝ, A1 < A2 ∧ A2 < boxAmax q ∧
          isATNEquil q A2 (phiT q A2) (phiN q (phiT q A2))) ∧
    (sharpMaxLoopGain2 witnessHighResilienceATN < 1 ∧
      (∃ A_uniq : ℝ, 0 < A_uniq ∧
        isATNEquil witnessHighResilienceATN A_uniq
          (phiT witnessHighResilienceATN A_uniq)
          (phiN witnessHighResilienceATN (phiT witnessHighResilienceATN A_uniq)) ∧
        phiN witnessHighResilienceATN (phiT witnessHighResilienceATN A_uniq) < (9 : ℝ) / 40 ∧
        ∀ A' T' N' : ℝ, 0 ≤ A' → isATNEquil witnessHighResilienceATN A' T' N' →
          A' = A_uniq ∧ T' = phiT witnessHighResilienceATN A_uniq ∧
          N' = phiN witnessHighResilienceATN (phiT witnessHighResilienceATN A_uniq)) ∧
      (∃ A_HRS : ℝ, isATNEquil witnessBistableATN A_HRS
          (phiT witnessBistableATN A_HRS)
          (phiN witnessBistableATN (phiT witnessBistableATN A_HRS)) ∧
        (1 : ℝ) / 2 < phiN witnessBistableATN (phiT witnessBistableATN A_HRS))) ∧
    (∀ {N : ℕ} (p : ATNParams) (W : Matrix (Fin N) (Fin N) ℝ) (dA dT A T N0 : ℝ),
      isATNEquil p A T N0 →
      networkATNRhsA p W dA (fun _ => A) (fun _ => T) (fun _ => N0) = 0 ∧
      networkATNRhsT p W dT (fun _ => A) (fun _ => T) (fun _ => N0) = 0 ∧
      networkATNRhsN (N := N) p (fun _ => p.r) (fun _ => A) (fun _ => T) (fun _ => N0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p kpA2 h2 hlt A _hA
    unfold psiMap phiA phiN phiT ATNParams.withProdA
    dsimp only
    exact div_lt_div_of_pos_right (by linarith) p.kdA_pos
  · intro p kdA2 h2 hlt A hA
    unfold psiMap phiA phiN phiT ATNParams.withClearA
    dsimp only
    have hnum : 0 < p.kpA + p.kNA *
        hillFunc p.alpha p.KMN
          (p.kTN * hillFunc p.gamma p.KMT ((p.kpT + p.kAT * hillFunc p.beta p.KMA A) / p.kdT) /
            (p.kr * p.r)) := by
      have h1 := hillFunc_nonneg p.beta p.KMA_pos hA
      have hT : 0 < (p.kpT + p.kAT * hillFunc p.beta p.KMA A) / p.kdT := by
        have := p.kpT_pos; have := p.kAT_pos; have := p.kdT_pos; positivity
      have hN : 0 < p.kTN * hillFunc p.gamma p.KMT
          ((p.kpT + p.kAT * hillFunc p.beta p.KMA A) / p.kdT) / (p.kr * p.r) := by
        have := p.kTN_pos; have := p.kr_pos; have := p.r_pos
        have := hillFunc_pos p.gamma p.KMT_pos hT
        positivity
      have := p.kpA_pos; have := p.kNA_pos
      have := hillFunc_nonneg p.alpha p.KMN_pos (le_of_lt hN)
      positivity
    exact div_lt_div_of_pos_left hnum h2 hlt
  · intro p kpT2 h2 hlt A hA
    set q := p.withProdT kpT2 h2
    have hT_lt : phiT p A < phiT q A := by
      unfold phiT q ATNParams.withProdT
      dsimp only
      exact div_lt_div_of_pos_right (by linarith) p.kdT_pos
    have hN_lt : phiN p (phiT p A) < phiN q (phiT q A) := by
      have hN_eq : phiN q (phiT q A) = phiN p (phiT q A) := rfl
      rw [hN_eq]
      exact phiN_strictMono p (le_of_lt (phiT_pos p hA)) hT_lt
    have hA_eq : phiA q (phiN q (phiT q A)) = phiA p (phiN q (phiT q A)) := rfl
    unfold psiMap
    rw [hA_eq]
    exact phiA_strictMono p (le_of_lt (phiN_pos p (phiT_pos p hA))) hN_lt
  · intro p kdT2 h2 hlt A hA
    set q := p.withClearT kdT2 h2
    have hT_lt : phiT p A < phiT q A := by
      unfold phiT q ATNParams.withClearT
      dsimp only
      have hnum : 0 < p.kpT + p.kAT * hillFunc p.beta p.KMA A := by
        have := p.kpT_pos; have := p.kAT_pos
        have := hillFunc_nonneg p.beta p.KMA_pos hA
        positivity
      exact div_lt_div_of_pos_left hnum h2 hlt
    have hN_lt : phiN p (phiT p A) < phiN q (phiT q A) := by
      have hN_eq : phiN q (phiT q A) = phiN p (phiT q A) := rfl
      rw [hN_eq]
      exact phiN_strictMono p (le_of_lt (phiT_pos p hA)) hT_lt
    have hA_eq : phiA q (phiN q (phiT q A)) = phiA p (phiN q (phiT q A)) := rfl
    unfold psiMap
    rw [hA_eq]
    exact phiA_strictMono p (le_of_lt (phiN_pos p (phiT_pos p hA))) hN_lt
  · intro p r2 h2 hlt
    dsimp only
    set q := p.withResilience r2 h2
    have hkr_lt : p.kr * p.r < p.kr * r2 := mul_lt_mul_of_pos_left hlt p.kr_pos
    have hkr_pos : 0 < p.kr * p.r := mul_pos p.kr_pos p.r_pos
    have hNmax : boxNmax q < boxNmax p := by
      unfold boxNmax q ATNParams.withResilience
      dsimp only
      exact div_lt_div_of_pos_left p.kTN_pos hkr_pos hkr_lt
    have hCoarse : coarseMaxLoopGain q < coarseMaxLoopGain p := by
      unfold coarseMaxLoopGain q ATNParams.withResilience
      dsimp only
      have h1 : 0 < (p.kNA * (p.alpha : ℝ) / (p.kdA * p.KMN)) *
          (p.kAT * (p.beta : ℝ) / (p.kdT * p.KMA)) := by
        have ha : (0 : ℝ) < (p.alpha : ℝ) := by
          have := p.alpha_ge_one; exact_mod_cast (show 0 < p.alpha by omega)
        have hb : (0 : ℝ) < (p.beta : ℝ) := by
          have := p.beta_ge_one; exact_mod_cast (show 0 < p.beta by omega)
        have := p.kNA_pos; have := p.kdA_pos; have := p.KMN_pos
        have := p.kAT_pos; have := p.kdT_pos; have := p.KMA_pos
        positivity
      have h3 : p.kTN * (p.gamma : ℝ) / (p.kr * r2 * p.KMT) <
          p.kTN * (p.gamma : ℝ) / (p.kr * p.r * p.KMT) := by
        have hg : (0 : ℝ) < (p.gamma : ℝ) := by
          have := p.gamma_ge_one; exact_mod_cast (show 0 < p.gamma by omega)
        have hnum : 0 < p.kTN * (p.gamma : ℝ) := mul_pos p.kTN_pos hg
        have hden_pos : 0 < p.kr * p.r * p.KMT := mul_pos hkr_pos p.KMT_pos
        have hden_lt : p.kr * p.r * p.KMT < p.kr * r2 * p.KMT :=
          mul_lt_mul_of_pos_right hkr_lt p.KMT_pos
        exact div_lt_div_of_pos_left hnum hden_pos hden_lt
      exact mul_lt_mul_of_pos_left h3 h1
    have hSharp : sharpMaxLoopGain2 q < sharpMaxLoopGain2 p := by
      unfold sharpMaxLoopGain2 q ATNParams.withResilience
      dsimp only
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h1 : 0 < (p.kNA * hillMaxSlope2 p.KMN / p.kdA) *
          (p.kAT * hillMaxSlope2 p.KMA / p.kdT) := by
        unfold hillMaxSlope2
        have := p.kNA_pos; have := p.kdA_pos; have := p.KMN_pos
        have := p.kAT_pos; have := p.kdT_pos; have := p.KMA_pos
        positivity
      have h3 : p.kTN * hillMaxSlope2 p.KMT / (p.kr * r2) <
          p.kTN * hillMaxSlope2 p.KMT / (p.kr * p.r) := by
        have hnum : 0 < p.kTN * hillMaxSlope2 p.KMT := by
          unfold hillMaxSlope2; have := p.kTN_pos; have := p.KMT_pos; positivity
        exact div_lt_div_of_pos_left hnum hkr_pos hkr_lt
      exact mul_lt_mul_of_pos_left h3 h1
    have hphiN : ∀ T : ℝ, 0 < T → phiN q T < phiN p T := by
      intro T hT
      unfold phiN q ATNParams.withResilience
      dsimp only
      have hnum : 0 < p.kTN * hillFunc p.gamma p.KMT T :=
        mul_pos p.kTN_pos (hillFunc_pos p.gamma p.KMT_pos hT)
      exact div_lt_div_of_pos_left hnum hkr_pos hkr_lt
    have hpsi : ∀ A : ℝ, 0 ≤ A → psiMap q A < psiMap p A := by
      intro A hA
      have hT_eq : phiT q A = phiT p A := rfl
      have hT_pos : 0 < phiT p A := phiT_pos p hA
      have hN_lt : phiN q (phiT p A) < phiN p (phiT p A) := hphiN (phiT p A) hT_pos
      have hN_pos : 0 < phiN q (phiT p A) := phiN_pos q hT_pos
      unfold psiMap
      rw [hT_eq]
      have hA_eq : phiA q (phiN q (phiT p A)) = phiA p (phiN q (phiT p A)) := rfl
      rw [hA_eq]
      exact phiA_strictMono p (le_of_lt hN_pos) hN_lt
    refine ⟨hNmax, hCoarse, hSharp, hphiN, hpsi, ?_⟩
    intro A1 hA1 hfp1
    have hAmin_eq : boxAmin q = boxAmin p := rfl
    have hAmin_lt : boxAmin q < A1 := by
      rw [hAmin_eq, ← hfp1]
      exact (phiA_bounds p (phiN_pos p (phiT_pos p hA1))).1
    have hAmin_pos : 0 < boxAmin q := div_pos q.kpA_pos q.kdA_pos
    have hga : psiMap q (boxAmin q) > boxAmin q :=
      (phiA_bounds q (phiN_pos q (phiT_pos q (le_of_lt hAmin_pos)))).1
    have hgb : psiMap q A1 < A1 := by
      have := hpsi A1 hA1
      linarith
    obtain ⟨A2, hmem, hfp2⟩ :=
      exists_psi_fixed_point_between q (le_of_lt hAmin_pos) hAmin_lt (Or.inl ⟨hga, hgb⟩)
    have hA2_pos : 0 ≤ A2 := le_of_lt (lt_trans hAmin_pos hmem.1)
    have hT_lt : phiT q A2 < phiT p A1 := by
      have : phiT q A2 = phiT p A2 := rfl
      rw [this]
      exact phiT_strictMono p hA2_pos hmem.2
    have hN_lt : phiN q (phiT q A2) < phiN p (phiT p A1) := by
      have h1 : phiN q (phiT q A2) < phiN p (phiT q A2) := hphiN _ (phiT_pos q hA2_pos)
      have h2 : phiN p (phiT q A2) < phiN p (phiT p A1) :=
        phiN_strictMono p (le_of_lt (phiT_pos q hA2_pos)) hT_lt
      linarith
    exact ⟨A2, hmem.1, hmem.2, (isATNEquil_iff_psi q A2 _ _).mpr ⟨rfl, rfl, hfp2⟩, hT_lt, hN_lt⟩
  · intro p kpA2 h2 hlt
    dsimp only
    set q := p.withProdA kpA2 h2
    intro A1 hA1 hfp1
    have hA1_lt_Amaxp : A1 < boxAmax p := by
      rw [← hfp1]
      exact (phiA_bounds p (phiN_pos p (phiT_pos p hA1))).2
    have hAmax_lt : boxAmax p < boxAmax q := by
      unfold boxAmax q ATNParams.withProdA
      dsimp only
      exact div_lt_div_of_pos_right (by linarith) p.kdA_pos
    have hA1_lt_Amaxq : A1 < boxAmax q := lt_trans hA1_lt_Amaxp hAmax_lt
    have hga : psiMap q A1 > A1 := by
      have hup : psiMap p A1 < psiMap q A1 := by
        unfold psiMap phiA phiN phiT q ATNParams.withProdA
        dsimp only
        exact div_lt_div_of_pos_right (by linarith) p.kdA_pos
      linarith
    have hgb : psiMap q (boxAmax q) < boxAmax q :=
      (phiA_bounds q (phiN_pos q (phiT_pos q (le_of_lt (lt_of_le_of_lt hA1 hA1_lt_Amaxq))))).2
    obtain ⟨A2, hmem, hfp2⟩ :=
      exists_psi_fixed_point_between q hA1 hA1_lt_Amaxq (Or.inl ⟨hga, hgb⟩)
    exact ⟨A2, hmem.1, hmem.2, (isATNEquil_iff_psi q A2 _ _).mpr ⟨rfl, rfl, hfp2⟩⟩
  · have hsharp_lt : sharpMaxLoopGain2 witnessHighResilienceATN < 1 := by
      unfold sharpMaxLoopGain2 hillMaxSlope2 witnessHighResilienceATN
        ATNParams.withResilience witnessBistableATN
      dsimp only
      have hs3_lt : Real.sqrt 3 < (7 : ℝ) / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have hs3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hcube : (Real.sqrt 3) ^ 3 < ((7 : ℝ) / 4) ^ 3 :=
        pow_lt_pow_left₀ hs3_lt hs3_nonneg (by decide)
      have hsimp :
          ((9 : ℝ) / 10 * (3 * Real.sqrt 3 / (8 * ((2 : ℝ) / 5))) / 1) *
          ((9 : ℝ) / 10 * (3 * Real.sqrt 3 / (8 * ((2 : ℝ) / 5))) / 1) *
          ((9 : ℝ) / 10 * (3 * Real.sqrt 3 / (8 * ((2 : ℝ) / 5))) / (1 * 4)) =
          ((9 : ℝ) / 10 * (15 / 16)) ^ 3 / 4 * (Real.sqrt 3) ^ 3 := by
        ring
      rw [hsimp]
      nlinarith
    have hAmin_pos : 0 < boxAmin witnessHighResilienceATN :=
      div_pos witnessHighResilienceATN.kpA_pos witnessHighResilienceATN.kdA_pos
    have hAmax_gt : boxAmin witnessHighResilienceATN < boxAmax witnessHighResilienceATN := by
      unfold boxAmin boxAmax
      exact div_lt_div_of_pos_right (by linarith [witnessHighResilienceATN.kNA_pos])
        witnessHighResilienceATN.kdA_pos
    have hga := (phiA_bounds witnessHighResilienceATN
      (phiN_pos witnessHighResilienceATN
        (phiT_pos witnessHighResilienceATN (le_of_lt hAmin_pos)))).1
    have hgb := (phiA_bounds witnessHighResilienceATN
      (phiN_pos witnessHighResilienceATN
        (phiT_pos witnessHighResilienceATN (le_of_lt (lt_trans hAmin_pos hAmax_gt))))).2
    obtain ⟨A_u, hAu_mem, hAu_fp⟩ :=
      exists_psi_fixed_point_between witnessHighResilienceATN (le_of_lt hAmin_pos) hAmax_gt
        (Or.inl ⟨hga, hgb⟩)
    have hAu_pos : 0 < A_u := lt_trans hAmin_pos hAu_mem.1
    have hN_u_lt : phiN witnessHighResilienceATN (phiT witnessHighResilienceATN A_u) <
        (9 : ℝ) / 40 := by
      have h1 : phiN witnessHighResilienceATN (phiT witnessHighResilienceATN A_u) <
          boxNmax witnessHighResilienceATN := by
        unfold boxNmax phiN
        have hkr := mul_pos witnessHighResilienceATN.kr_pos witnessHighResilienceATN.r_pos
        have hH := hillFunc_lt_one witnessHighResilienceATN.gamma
          witnessHighResilienceATN.KMT_pos
          (le_of_lt (phiT_pos witnessHighResilienceATN (le_of_lt hAu_pos)))
        exact div_lt_div_of_pos_right (by have := witnessHighResilienceATN.kTN_pos; nlinarith) hkr
      have hbox : boxNmax witnessHighResilienceATN = (9 : ℝ) / 40 := by
        unfold boxNmax witnessHighResilienceATN ATNParams.withResilience witnessBistableATN
        norm_num
      linarith
    obtain ⟨_, _, ⟨A_HRS, hHRS_mem, hHRS_fp, _⟩⟩ := witnessBistable_bounds_and_equilibria
    have hN_HRS_gt : (1 : ℝ) / 2 <
        phiN witnessBistableATN (phiT witnessBistableATN A_HRS) := by
      have h1 : phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2)) <
          phiN witnessBistableATN (phiT witnessBistableATN A_HRS) :=
        phiN_strictMono witnessBistableATN
          (le_of_lt (phiT_pos witnessBistableATN (by norm_num)))
          (phiT_strictMono witnessBistableATN (by norm_num) hHRS_mem.1)
      have h2 : (1 : ℝ) / 2 < phiN witnessBistableATN (phiT witnessBistableATN ((1 : ℝ) / 2)) := by
        unfold phiN phiT hillFunc witnessBistableATN; norm_num
      linarith
    refine ⟨hsharp_lt, ⟨A_u, hAu_pos,
      (isATNEquil_iff_psi witnessHighResilienceATN A_u _ _).mpr ⟨rfl, rfl, hAu_fp⟩,
      hN_u_lt, ?_⟩,
      ⟨A_HRS, (isATNEquil_iff_psi witnessBistableATN A_HRS _ _).mpr ⟨rfl, rfl, hHRS_fp⟩,
        hN_HRS_gt⟩⟩
    intro A' T' N' hA' heq'
    obtain ⟨rfl, rfl, hfp'⟩ := (isATNEquil_iff_psi witnessHighResilienceATN A' T' N').mp heq'
    have hsq3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    have hlip := psiMap_lipschitz_of_bounds witnessHighResilienceATN
      (by unfold hillMaxSlope2; have := witnessHighResilienceATN.KMN_pos; positivity)
      (by unfold hillMaxSlope2; have := witnessHighResilienceATN.KMA_pos; positivity)
      (by unfold hillMaxSlope2; have := witnessHighResilienceATN.KMT_pos; positivity)
      (fun x hx => hillDeriv_two_le_sharp witnessHighResilienceATN.KMN_pos hx)
      (fun x hx => hillDeriv_two_le_sharp witnessHighResilienceATN.KMA_pos hx)
      (fun x hx => hillDeriv_two_le_sharp witnessHighResilienceATN.KMT_pos hx)
      hA' (le_of_lt hAu_pos)
    change |psiMap witnessHighResilienceATN A' - psiMap witnessHighResilienceATN A_u| ≤
      sharpMaxLoopGain2 witnessHighResilienceATN * |A' - A_u| at hlip
    rw [hfp', hAu_fp] at hlip
    have hAeq : A' = A_u := by
      have h0 : |A' - A_u| = 0 := by nlinarith [abs_nonneg (A' - A_u)]
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    subst hAeq
    exact ⟨rfl, rfl, rfl⟩
  · intro N p W dA dT A T N0 ⟨hA, hT, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i
      unfold networkATNRhsA fickianDiffusionRhs
      rw [graphLaplacian_mulVec_eq]
      simp [hA]
    · ext i
      unfold networkATNRhsT fickianDiffusionRhs
      rw [graphLaplacian_mulVec_eq]
      simp [hT]
    · ext i
      unfold networkATNRhsN
      exact hN

/-! ### Theorem Suite 7: ADNI 148-ROI Benchmarks, Braak Accuracy, Criticality & Relaxation -/

/-- **Suite 7 (`pp. 6-21`, `Figs. 2H, 3, 6, 7, 8`)**:
    Verifies all published quantitative ADNI 148-ROI empirical benchmarks of Zhang et al. (2022)
    alongside the exact Laplacian relaxation-time stratification law (`lambda_2^AD < lambda_2^CN ->
    tau_AD > tau_CN`):
    cohort and Destrieux-148 ODE/hyperparameter counts (`1616`, `320 = 241 + 79`, `148 = 2 * 74`,
    `444` ODE states, `16` hyperparameters), ROC AUC ordering (`0.7599 > 0.7139 > 0.6387 > 1/2`)
    and specificity-over-sensitivity margins, exact Braak staging accuracies (`124/148 = 31/37`
    amyloid, `120/148 = 30/37` tau), vulnerable region proportions (`9/14`, `5/14`), critical vs.
    hub vs. random transmissibility ratios (`49/32 > 3/2`, `49/24 > 2`), metabolic vs. diffusion
    variance-explained (`r^2`) dominance (`750x` to `> 27000x`), and Fig. 2H relaxation-time
    stratification. -/
theorem solution_adni_148roi_benchmarks_and_criticality :
    (let s := witnessZhang2022Stats;
      s.nCN + s.nAD = s.nTrained ∧
      s.nTrained < s.nQCPassed ∧
      2 * s.nLeftHemiROI = s.nDestrieuxROI ∧
      3 * s.nDestrieuxROI = s.nODEStates ∧
      s.nHyperparams = 16) ∧
    (let s := witnessZhang2022Stats;
      (1 : ℝ) / 2 < s.rocAucN ∧ s.rocAucN < s.rocAucT ∧ s.rocAucT < s.rocAucA ∧
      s.rocSensA < s.rocSpecA ∧ s.rocSensT < s.rocSpecT ∧ s.rocSensN < s.rocSpecN ∧
      s.rocAccN < s.rocAccT ∧ s.rocAccT < s.rocAccA) ∧
    (let s := witnessZhang2022Stats;
      ((s.nDestrieuxROI - s.braakMisclassAMidToLate - s.braakMisclassAToCN : ℕ) : ℝ) /
          (s.nDestrieuxROI : ℝ) = (31 : ℝ) / 37 ∧
      (8378 : ℝ) / 10000 < (31 : ℝ) / 37 ∧ (31 : ℝ) / 37 < (8379 : ℝ) / 10000 ∧
      ((s.nDestrieuxROI - s.braakMisclassTToLRS : ℕ) : ℝ) /
          (s.nDestrieuxROI : ℝ) = (30 : ℝ) / 37 ∧
      (8108 : ℝ) / 10000 < (30 : ℝ) / 37 ∧ (30 : ℝ) / 37 < (8109 : ℝ) / 10000) ∧
    (let s := witnessZhang2022Stats;
      (s.nVulnerableNodes : ℝ) / (s.nDestrieuxROI : ℝ) < (1 : ℝ) / 10 ∧
      (6428 : ℝ) / 10000 < (s.nVulTempOccNodes : ℝ) / (s.nVulnerableNodes : ℝ) ∧
      (s.nVulTempOccNodes : ℝ) / (s.nVulnerableNodes : ℝ) < (6429 : ℝ) / 10000 ∧
      (3571 : ℝ) / 10000 < (s.nVulWorst10PctNodes : ℝ) / (s.nVulnerableNodes : ℝ) ∧
      (s.nVulWorst10PctNodes : ℝ) / (s.nVulnerableNodes : ℝ) < (3572 : ℝ) / 10000 ∧
      s.nVulTempOccNodes + s.nVulWorst10PctNodes = s.nVulnerableNodes) ∧
    (let s := witnessZhang2022Stats;
      (3 : ℝ) / 2 < (s.nImpactCritical : ℝ) / (s.nImpactHub : ℝ) ∧
      (2 : ℝ) < (s.nImpactCritical : ℝ) / (s.nImpactRandom : ℝ) ∧
      (33 : ℝ) / 100 < (s.nImpactCritical : ℝ) / (s.nDestrieuxROI : ℝ)) ∧
    (let s := witnessZhang2022Stats;
      s.r2ProdA / s.r2DiffA = 750 ∧
      s.r2ClearA / s.r2DiffA = 4500 ∧
      (27000 : ℝ) < s.r2ClearT / s.r2DiffT ∧
      (1700 : ℝ) < s.r2Resilience / s.r2DiffA ∧
      s.r2DiffT < s.r2DiffA ∧ s.r2DiffA < s.r2ProdA ∧ s.r2ProdA < s.r2ClearA) ∧
    (∀ d lam2AD lam2CN : ℝ, 0 < d → 0 < lam2AD → lam2AD < lam2CN →
      relaxationTimeExact d lam2CN < relaxationTimeExact d lam2AD ∧
      relaxationTimePaper lam2CN < relaxationTimePaper lam2AD) ∧
    (relaxationTimePaper ((2 : ℝ) / 13) = (13 : ℝ) / 2 ∧
      relaxationTimePaper ((10 : ℝ) / 71) = (71 : ℝ) / 10 ∧
      relaxationTimePaper ((2 : ℝ) / 13) < relaxationTimePaper ((10 : ℝ) / 71)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessZhang2022Stats; norm_num
  · unfold witnessZhang2022Stats; norm_num
  · unfold witnessZhang2022Stats; norm_num
  · unfold witnessZhang2022Stats; norm_num
  · unfold witnessZhang2022Stats; norm_num
  · unfold witnessZhang2022Stats; norm_num
  · intro d lam2AD lam2CN hd hAD hlt
    unfold relaxationTimeExact relaxationTimePaper
    exact ⟨div_lt_div_of_pos_left one_pos (mul_pos hd hAD) (mul_lt_mul_of_pos_left hlt hd),
      div_lt_div_of_pos_left one_pos hAD hlt⟩
  · unfold relaxationTimePaper; norm_num

end

end BioProblems.AlzheimerATNBistableDiffusion
