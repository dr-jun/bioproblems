import BioProblems.Statements.DualDiffusionDrugPerturbation

/-!
# Formal Proofs for Doloris: Dual Conditional Diffusion Implicit Bridges with Sparsity Masking

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering all 28 display equations (`Eqs. 1-28`), published benchmark tables (`Tables 1-2`), and
all 6 verbatim-verified published mathematical/equation errata (audited directly against
`iclr2026_conference.tex` and `table.tex`) for:

Changxi Chi, Jun Xia, Yufei Huang, Zhuoli Ouyang, Cheng Tan, Yunfan Liu, Jingbo Zhou, Chang Yu,
Liangyu Yuan, Siyuan Li, Zelin Zang & Stan Z. Li (2025 / ICLR 2026),
*Doloris: Dual Conditional Diffusion Implicit Bridges with Sparsity Masking Strategy for Unpaired
Single-Cell Perturbation Estimation*, arXiv:2506.21107 (`cs.LG`, `q-bio.MN`).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.DualDiffusionDrugPerturbation

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma exp_four_thirds_gt_37_tenths : (37 : ℝ) / 10 < Real.exp ((4 : ℝ) / 3) := by
  have hexp1 : (27 : ℝ) / 10 < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hpow4 : ((27 : ℝ) / 10) ^ 4 < (Real.exp 1) ^ 4 := by
    gcongr
  have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hcube : (Real.exp ((4 : ℝ) / 3)) ^ 3 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hgt : ((37 : ℝ) / 10) ^ 3 < (Real.exp ((4 : ℝ) / 3)) ^ 3 := by
    rw [hcube, ← hexp4]
    have hnum : ((37 : ℝ) / 10) ^ 3 < ((27 : ℝ) / 10) ^ 4 := by norm_num
    linarith
  have hpos : 0 < Real.exp ((4 : ℝ) / 3) := Real.exp_pos _
  by_contra hle
  push Not at hle
  have hcube_le : (Real.exp ((4 : ℝ) / 3)) ^ 3 ≤ ((37 : ℝ) / 10) ^ 3 := by
    gcongr
  linarith

private lemma bernKL_nonneg {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ bernKL q p := by
  unfold bernKL
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hlog1 : Real.log (p / q) ≤ p / q - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have hlog2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1p h1q)
  have hinv1 : Real.log (q / p) = -Real.log (p / q) := by
    rw [← Real.log_inv, inv_div]
  have hinv2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv1, hinv2]
  have ha : q * (1 - p / q) ≤ q * (-Real.log (p / q)) := by
    nlinarith
  have hb : (1 - q) * (1 - (1 - p) / (1 - q)) ≤ (1 - q) * (-Real.log ((1 - p) / (1 - q))) := by
    nlinarith
  have hsum : q * (1 - p / q) + (1 - q) * (1 - (1 - p) / (1 - q)) = 0 := by
    field_simp [ne_of_gt hq0, ne_of_gt h1q]
    ring
  linarith

private lemma bernKL_pos_of_ne {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (hne : p ≠ q) : 0 < bernKL q p := by
  unfold bernKL
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hne1 : p / q ≠ 1 := by
    intro heq
    have : p = q := by
      have hmul := congrArg (fun z : ℝ => z * q) heq
      rw [div_mul_cancel₀ p (ne_of_gt hq0), one_mul] at hmul
      exact hmul
    exact hne this
  have hne2 : (1 - p) / (1 - q) ≠ 1 := by
    intro heq
    have : 1 - p = 1 - q := by
      have hmul := congrArg (fun z : ℝ => z * (1 - q)) heq
      rw [div_mul_cancel₀ (1 - p) (ne_of_gt h1q), one_mul] at hmul
      exact hmul
    exact hne (by linarith)
  have hlog1 : Real.log (p / q) < p / q - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hp0 hq0) hne1
  have hlog2 : Real.log ((1 - p) / (1 - q)) < (1 - p) / (1 - q) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos h1p h1q) hne2
  have hinv1 : Real.log (q / p) = -Real.log (p / q) := by
    rw [← Real.log_inv, inv_div]
  have hinv2 : Real.log ((1 - q) / (1 - p)) = -Real.log ((1 - p) / (1 - q)) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv1, hinv2]
  have ha : q * (1 - p / q) < q * (-Real.log (p / q)) := by
    nlinarith
  have hb : (1 - q) * (1 - (1 - p) / (1 - q)) < (1 - q) * (-Real.log ((1 - p) / (1 - q))) := by
    nlinarith
  have hsum : q * (1 - p / q) + (1 - q) * (1 - (1 - p) / (1 - q)) = 0 := by
    field_simp [ne_of_gt hq0, ne_of_gt h1q]
    ring
  linarith

private lemma euclidDist_symm {d : ℕ} (u v : Fin d → ℝ) :
    euclidDist u v = euclidDist v u := by
  unfold euclidDist
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma euclidDist_self {d : ℕ} (u : Fin d → ℝ) :
    euclidDist u u = 0 := by
  unfold euclidDist
  simp

private lemma euclidDist_fin1 (a b : ℝ) :
    euclidDist (vec1 a) (vec1 b) = |a - b| := by
  unfold euclidDist vec1
  rw [Fin.sum_univ_one]
  simpa using Real.sqrt_sq_eq_abs (a - b)

/-! ### Suite 1: Forward Diffusion Marginals, SNR, `x_0 <-> eps` Equivalence & Verbatim Erratum 1 -/

/-- **Suite 1 (`Eqs. 1, 2, 6, 7, 11, 12` & Verbatim Erratum 1)**:
    Proves exact VP forward marginal variance preservation and standard-Gaussian stationarity,
    strict monotonicity and inversion of the true channel `SNR(alpha_bar) = alpha_bar / (1 - alpha_bar)`,
    exact bidirectional `x_0 <-> eps` bijection (`Eq. 6`) with finite-dimensional MSE conversion
    ratio `SNR(alpha_bar)`, noisy control moment scaling and negative-orthant leakage (`Eq. 12`),
    and **Verbatim Erratum 1** (refuting line 111's claim that `alpha_bar_t` is the SNR and
    line 160's unweighted objective equivalence whenever `alpha_bar_t != 1/2`). -/
theorem solution_forward_diffusion_snr_equivalence :
    -- (1a) Exact VP marginal variance stationarity & positivity
    (∀ αbar : ℝ, forwardVariance αbar 1 = 1) ∧
    (∀ αbar v0 : ℝ, 0 < αbar → αbar < 1 → 0 ≤ v0 → 0 < forwardVariance αbar v0) ∧
    -- (1b) Exact SNR strict monotonicity and inverse recovery
    (∀ α1 α2 : ℝ, 0 < α1 → α1 < α2 → α2 < 1 → diffusionSNR α1 < diffusionSNR α2) ∧
    (∀ αbar : ℝ, 0 < αbar → αbar < 1 →
      diffusionSNR αbar / (1 + diffusionSNR αbar) = αbar) ∧
    -- (1c) Exact x_0 <-> eps bijection (Eq. 6) and vector MSE proportionality
    (∀ αbar x0 ε : ℝ, 0 < αbar → αbar < 1 →
      x0FromEps αbar (forwardSample αbar x0 ε) ε = x0 ∧
      epsFromX0 αbar (forwardSample αbar x0 ε) x0 = ε) ∧
    (∀ {ι : Type*} (S : Finset ι) (αbar : ℝ) (x0 xhat ε : ι → ℝ),
      0 < αbar → αbar < 1 →
      ∑ i ∈ S, (ε i - epsFromX0 αbar (forwardSample αbar (x0 i) (ε i)) (xhat i)) ^ 2 =
        diffusionSNR αbar * ∑ i ∈ S, (x0 i - xhat i) ^ 2) ∧
    -- (1d) Verbatim Erratum 1: SNR strictly exceeds alpha_bar everywhere on (0, 1),
    -- diverges arbitrarily while alpha_bar < 1, and breaks unweighted loss equality off alpha_bar = 1/2
    (∀ αbar : ℝ, 0 < αbar → αbar < 1 →
      diffusionSNR αbar - αbar = αbar ^ 2 / (1 - αbar) ∧ αbar < diffusionSNR αbar) ∧
    (diffusionSNR ((1 : ℝ) / 2) = 1 ∧ (∀ M : ℝ, 0 < M →
      let αM := M / (M + 1)
      0 < αM ∧ αM < 1 ∧ diffusionSNR αM = M)) ∧
    (∀ αbar x0 xhat ε : ℝ, 0 < αbar → αbar < 1 → αbar ≠ (1 : ℝ) / 2 → x0 ≠ xhat →
      (ε - epsFromX0 αbar (forwardSample αbar x0 ε) xhat) ^ 2 ≠ (x0 - xhat) ^ 2) ∧
    -- (1e) Eq. (12) noisy control mean/unit-step scaling & negative-orthant leakage for 0 < mu < sigma
    (∀ μ σ : ℝ, noisyControl μ σ 0 = μ ∧ (noisyControl μ σ 1 - μ) ^ 2 = σ ^ 2 ∧
      (0 < μ → μ < σ → noisyControl μ σ (-1) < 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro αbar
    unfold forwardVariance
    ring
  · intro αbar v0 hα0 hα1 hv0
    unfold forwardVariance
    nlinarith
  · intro α1 α2 hα1 hlt hα2
    unfold diffusionSNR
    have h1 : 0 < 1 - α1 := by linarith
    have h2 : 0 < 1 - α2 := by linarith
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith
  · intro αbar hα0 hα1
    unfold diffusionSNR
    have h1 : 1 - αbar ≠ 0 := by linarith
    have hden : 1 + αbar / (1 - αbar) = 1 / (1 - αbar) := by
      field_simp [h1]
      ring
    rw [hden]
    field_simp [h1]
  · intro αbar x0 ε hα0 hα1
    have hsq1 : Real.sqrt αbar ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα0)
    have hsq2 : Real.sqrt (1 - αbar) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    constructor
    · unfold x0FromEps forwardSample
      field_simp [hsq1]
      ring
    · unfold epsFromX0 forwardSample
      field_simp [hsq2]
      ring
  · intro ι S αbar x0 xhat ε hα0 hα1
    have h1α : 0 < 1 - αbar := by linarith
    have hsq1 : Real.sqrt αbar ^ 2 = αbar := Real.sq_sqrt (le_of_lt hα0)
    have hsq2 : Real.sqrt (1 - αbar) ^ 2 = 1 - αbar := Real.sq_sqrt (le_of_lt h1α)
    have hsq2_ne : Real.sqrt (1 - αbar) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1α)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold epsFromX0 forwardSample diffusionSNR
    have hdiff :
        ε i - (Real.sqrt αbar * x0 i + Real.sqrt (1 - αbar) * ε i - Real.sqrt αbar * xhat i) /
          Real.sqrt (1 - αbar) =
        -(Real.sqrt αbar / Real.sqrt (1 - αbar)) * (x0 i - xhat i) := by
      field_simp [hsq2_ne]
      ring
    rw [hdiff]
    have hsq : (-(Real.sqrt αbar / Real.sqrt (1 - αbar)) * (x0 i - xhat i)) ^ 2 =
        (Real.sqrt αbar ^ 2 / Real.sqrt (1 - αbar) ^ 2) * (x0 i - xhat i) ^ 2 := by
      ring
    rw [hsq, hsq1, hsq2]
  · intro αbar hα0 hα1
    have h1 : 0 < 1 - αbar := by linarith
    have hsub : diffusionSNR αbar - αbar = αbar ^ 2 / (1 - αbar) := by
      unfold diffusionSNR
      field_simp [ne_of_gt h1]
      ring
    have hpos : 0 < αbar ^ 2 / (1 - αbar) := div_pos (sq_pos_of_pos hα0) h1
    exact ⟨hsub, by linarith⟩
  · constructor
    · unfold diffusionSNR; norm_num
    · intro M hM
      dsimp only
      have hM1 : 0 < M + 1 := by linarith
      have hpos : 0 < M / (M + 1) := div_pos hM hM1
      have hlt : M / (M + 1) < 1 := by
        rw [div_lt_one hM1]
        linarith
      refine ⟨hpos, hlt, ?_⟩
      unfold diffusionSNR
      have h1 : 1 - M / (M + 1) = 1 / (M + 1) := by
        field_simp [ne_of_gt hM1]
        ring
      rw [h1]
      field_simp [ne_of_gt hM1]
  · intro αbar x0 xhat ε hα0 hα1 hne_half hne_x
    have h1α : 0 < 1 - αbar := by linarith
    have hsq1 : Real.sqrt αbar ^ 2 = αbar := Real.sq_sqrt (le_of_lt hα0)
    have hsq2 : Real.sqrt (1 - αbar) ^ 2 = 1 - αbar := Real.sq_sqrt (le_of_lt h1α)
    have hsq2_ne : Real.sqrt (1 - αbar) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1α)
    have hrel :
        (ε - epsFromX0 αbar (forwardSample αbar x0 ε) xhat) ^ 2 =
        diffusionSNR αbar * (x0 - xhat) ^ 2 := by
      unfold epsFromX0 forwardSample diffusionSNR
      have hdiff :
          ε - (Real.sqrt αbar * x0 + Real.sqrt (1 - αbar) * ε - Real.sqrt αbar * xhat) /
            Real.sqrt (1 - αbar) =
          -(Real.sqrt αbar / Real.sqrt (1 - αbar)) * (x0 - xhat) := by
        field_simp [hsq2_ne]
        ring
      rw [hdiff]
      have hsq : (-(Real.sqrt αbar / Real.sqrt (1 - αbar)) * (x0 - xhat)) ^ 2 =
          (Real.sqrt αbar ^ 2 / Real.sqrt (1 - αbar) ^ 2) * (x0 - xhat) ^ 2 := by
        ring
      rw [hsq, hsq1, hsq2]
    rw [hrel]
    intro heq
    have hxsq : 0 < (x0 - xhat) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_x)
    have hsnr1 : diffusionSNR αbar = 1 := by
      have := mul_right_cancel₀ (ne_of_gt hxsq) (by linarith : diffusionSNR αbar * (x0 - xhat) ^ 2 = 1 * (x0 - xhat) ^ 2)
      exact this
    unfold diffusionSNR at hsnr1
    have hmul : αbar = 1 - αbar := by
      have := congrArg (fun z : ℝ => z * (1 - αbar)) hsnr1
      rw [div_mul_cancel₀ αbar (ne_of_gt h1α), one_mul] at this
      exact this
    exact hne_half (by linarith)
  · intro μ σ
    unfold noisyControl
    refine ⟨by ring, by ring, ?_⟩
    intro _ hlt
    linarith

/-! ### Suite 2: DDIM Determinism, Invertibility, Finite-NFE Contraction & Verbatim Erratum 2 -/

/-- **Suite 2 (`Eq. 3` & Verbatim Erratum 2)**:
    Proves exact deterministic DDIM (`eta = 0`) one-step oracle consistency, exact stochastic
    variance preservation `(sqrt(1 - alpha_prev - eta^2))^2 + eta^2 = 1 - alpha_prev` on
    `0 <= eta^2 <= 1 - alpha_prev`, exact bidirectional DDIM invertibility (`ddimDetInvStep` and
    `ddimDetStep` are exact inverses for arbitrary shared noise estimates), exact discrete finite-
    step cosine contraction `ddimCosineFactor < 1` for `alpha_prev != alpha_curr` (explaining low-
    NFE variance loss in Appendix A.3), and **Verbatim Erratum 2** (proving Eq. 3's raw scalar
    `eta` fails real-domain validity universally at canonical DDPM `eta = 1` for all `alpha_prev > 0`
    and at `alpha_0 = 1` for all `eta != 0`, contrasted with Song et al. 2021's corrected
    `ddimSongSigmaSq` which remains strictly valid for all `0 < alpha_curr < alpha_prev < 1` and
    `0 <= eta <= 1`). -/
theorem solution_ddim_determinism_invertibility_and_erratum2 :
    -- (2a) Exact deterministic DDIM (eta = 0) one-step consistency with exact oracle noise
    (∀ αprev αcurr x0 ε : ℝ, 0 < αcurr → αcurr < 1 →
      ddimDetStep αprev αcurr (forwardSample αcurr x0 ε) ε = forwardSample αprev x0 ε) ∧
    -- (2b) Exact noise-variance conservation on valid domain 0 <= eta^2 <= 1 - alpha_prev
    (∀ αprev η : ℝ, η ^ 2 ≤ 1 - αprev →
      Real.sqrt (1 - αprev - η ^ 2) ^ 2 + η ^ 2 = 1 - αprev) ∧
    -- (2c) Exact bidirectional DDIM invertibility (forward encoding <-> reverse decoding)
    (∀ αprev αcurr xt xprev epsHat : ℝ, 0 < αprev → 0 < αcurr →
      ddimDetInvStep αprev αcurr (ddimDetStep αprev αcurr xt epsHat) epsHat = xt ∧
      ddimDetStep αprev αcurr (ddimDetInvStep αprev αcurr xprev epsHat) epsHat = xprev) ∧
    -- (2d) Exact discrete DDIM cosine contraction for unit-variance Gaussian MMSE denoising
    (∀ αprev αcurr μ z : ℝ, 0 < αprev → αprev < 1 → 0 < αcurr → αcurr < 1 →
      let xt := Real.sqrt αcurr * μ + z
      let epsStar := Real.sqrt (1 - αcurr) * z
      ddimDetStep αprev αcurr xt epsStar =
        Real.sqrt αprev * μ + ddimCosineFactor αprev αcurr * z) ∧
    (∀ αprev αcurr : ℝ, 0 < αprev → αprev < 1 → 0 < αcurr → αcurr < 1 → αprev ≠ αcurr →
      ddimCosineFactor αprev αcurr < 1) ∧
    -- (2e) Verbatim Erratum 2: Eq. 3 raw eta real-domain breakdown vs Song et al. 2021 sigma_t(eta)
    (∀ αprev : ℝ, 0 < αprev → 1 - αprev - (1 : ℝ) ^ 2 < 0) ∧
    (∀ η : ℝ, η ≠ 0 → 1 - (1 : ℝ) - η ^ 2 < 0) ∧
    (∀ αprev αcurr η : ℝ, 0 < αcurr → αcurr < αprev → αprev < 1 → 0 ≤ η → η ≤ 1 →
      1 - αprev - ddimSongSigmaSq αprev αcurr η =
        ((1 - αprev) * (αcurr * (1 - αprev) + (1 - η ^ 2) * (αprev - αcurr))) /
          (αprev * (1 - αcurr)) ∧
      0 < 1 - αprev - ddimSongSigmaSq αprev αcurr η) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro αprev αcurr x0 ε hαc0 _
    unfold ddimDetStep ddimStep x0FromEps forwardSample
    have hsq : Real.sqrt αcurr ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαc0)
    have hsub : (1 - αprev - (0 : ℝ) ^ 2) = 1 - αprev := by ring
    rw [hsub]
    field_simp [hsq]
    ring
  · intro αprev η hη
    have hnn : 0 ≤ 1 - αprev - η ^ 2 := by linarith
    rw [Real.sq_sqrt hnn]
    ring
  · intro αprev αcurr xt xprev epsHat hαp hαc
    have hsp : Real.sqrt αprev ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαp)
    have hsc : Real.sqrt αcurr ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαc)
    constructor
    · unfold ddimDetInvStep ddimDetStep ddimStep x0FromEps
      have hsub : (1 - αprev - (0 : ℝ) ^ 2) = 1 - αprev := by ring
      rw [hsub]
      field_simp [hsp, hsc]
      ring
    · unfold ddimDetStep ddimStep ddimDetInvStep x0FromEps
      have hsub : (1 - αprev - (0 : ℝ) ^ 2) = 1 - αprev := by ring
      rw [hsub]
      field_simp [hsp, hsc]
      ring
  · intro αprev αcurr μ z hαp0 hαp1 hαc0 hαc1
    dsimp only
    unfold ddimDetStep ddimStep x0FromEps ddimCosineFactor
    have h1p : 0 ≤ 1 - αprev := by linarith
    have h1c : 0 ≤ 1 - αcurr := by linarith
    have hsc : Real.sqrt αcurr ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hαc0)
    have hsq1c : Real.sqrt (1 - αcurr) * Real.sqrt (1 - αcurr) = 1 - αcurr :=
      Real.mul_self_sqrt h1c
    have hsqc : Real.sqrt αcurr * Real.sqrt αcurr = αcurr :=
      Real.mul_self_sqrt (le_of_lt hαc0)
    have hsub : (1 - αprev - (0 : ℝ) ^ 2) = 1 - αprev := by ring
    rw [hsub, Real.sqrt_mul (le_of_lt hαp0), Real.sqrt_mul h1p]
    have hx0 :
        (Real.sqrt αcurr * μ + z - Real.sqrt (1 - αcurr) * (Real.sqrt (1 - αcurr) * z)) /
          Real.sqrt αcurr =
        μ + Real.sqrt αcurr * z := by
      have hnum :
          Real.sqrt αcurr * μ + z - Real.sqrt (1 - αcurr) * (Real.sqrt (1 - αcurr) * z) =
          Real.sqrt αcurr * μ + αcurr * z := by
        have : Real.sqrt (1 - αcurr) * (Real.sqrt (1 - αcurr) * z) = (1 - αcurr) * z := by
          rw [← mul_assoc, hsq1c]
        rw [this]
        ring
      rw [hnum]
      field_simp [hsc]
      have hfac : Real.sqrt αcurr * (μ + Real.sqrt αcurr * z) =
          Real.sqrt αcurr * μ + (Real.sqrt αcurr * Real.sqrt αcurr) * z := by ring
      rw [hfac, hsqc]
    rw [hx0]
    ring
  · intro αprev αcurr hαp0 hαp1 hαc0 hαc1 hne
    unfold ddimCosineFactor
    have h1p : 0 < 1 - αprev := by linarith
    have h1c : 0 < 1 - αcurr := by linarith
    have hc_nonneg : 0 ≤ Real.sqrt (αprev * αcurr) + Real.sqrt ((1 - αprev) * (1 - αcurr)) := by
      positivity
    have hdiff_ne : Real.sqrt (αprev * (1 - αcurr)) - Real.sqrt ((1 - αprev) * αcurr) ≠ 0 := by
      intro heq
      have heq' : Real.sqrt (αprev * (1 - αcurr)) = Real.sqrt ((1 - αprev) * αcurr) := by
        linarith
      have hsq := congrArg (fun z : ℝ => z ^ 2) heq'
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      exact hne (by linarith)
    have hsq_pos : 0 < (Real.sqrt (αprev * (1 - αcurr)) - Real.sqrt ((1 - αprev) * αcurr)) ^ 2 :=
      sq_pos_of_ne_zero hdiff_ne
    have hlagrange :
        (Real.sqrt (αprev * αcurr) + Real.sqrt ((1 - αprev) * (1 - αcurr))) ^ 2 +
        (Real.sqrt (αprev * (1 - αcurr)) - Real.sqrt ((1 - αprev) * αcurr)) ^ 2 = 1 := by
      have h1 : Real.sqrt (αprev * αcurr) ^ 2 = αprev * αcurr := Real.sq_sqrt (by positivity)
      have h2 : Real.sqrt ((1 - αprev) * (1 - αcurr)) ^ 2 = (1 - αprev) * (1 - αcurr) :=
        Real.sq_sqrt (by positivity)
      have h3 : Real.sqrt (αprev * (1 - αcurr)) ^ 2 = αprev * (1 - αcurr) :=
        Real.sq_sqrt (by positivity)
      have h4 : Real.sqrt ((1 - αprev) * αcurr) ^ 2 = (1 - αprev) * αcurr :=
        Real.sq_sqrt (by positivity)
      have hcross :
          Real.sqrt (αprev * αcurr) * Real.sqrt ((1 - αprev) * (1 - αcurr)) =
          Real.sqrt (αprev * (1 - αcurr)) * Real.sqrt ((1 - αprev) * αcurr) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      nlinarith
    have hsq_lt : (Real.sqrt (αprev * αcurr) + Real.sqrt ((1 - αprev) * (1 - αcurr))) ^ 2 < 1 := by
      linarith
    nlinarith
  · intro αprev hαp
    linarith
  · intro η hη
    have hsq : 0 < η ^ 2 := sq_pos_of_ne_zero hη
    linarith
  · intro αprev αcurr η hαc0 hlt hαp1 hη0 hη1
    unfold ddimSongSigmaSq
    have hαp0 : 0 < αprev := lt_trans hαc0 hlt
    have h1p : 0 < 1 - αprev := by linarith
    have h1c : 0 < 1 - αcurr := by linarith
    have hfact :
        1 - αprev - η ^ 2 * ((1 - αprev) / (1 - αcurr)) * (1 - αcurr / αprev) =
        ((1 - αprev) * (αcurr * (1 - αprev) + (1 - η ^ 2) * (αprev - αcurr))) /
          (αprev * (1 - αcurr)) := by
      field_simp [ne_of_gt hαp0, ne_of_gt h1c]
      ring
    refine ⟨hfact, ?_⟩
    rw [hfact]
    have h1η : 0 ≤ 1 - η ^ 2 := by nlinarith
    have hnum : 0 < (1 - αprev) * (αcurr * (1 - αprev) + (1 - η ^ 2) * (αprev - αcurr)) := by
      have hterm1 : 0 < αcurr * (1 - αprev) := mul_pos hαc0 h1p
      have hterm2 : 0 ≤ (1 - η ^ 2) * (αprev - αcurr) := mul_nonneg h1η (by linarith)
      exact mul_pos h1p (by linarith)
    exact div_pos hnum (mul_pos hαp0 h1c)

/-! ### Suite 3: Continuous VP PF-ODE, DDIB Optimal Transport & Verbatim Erratum 3 -/

/-- **Suite 3 (`Eqs. 4, 5, 15, 16` & Verbatim Erratum 3)**:
    Proves via exact `HasDerivAt` that the Variance-Preserving PF-ODE is solved identically for
    any Gaussian distribution `N(mu, sigma_0^2)` by `pfOdeTraj`, proves exact DDIB bridge cycle
    consistency (`s -> l -> t -> l -> s`), identity bridge, group transitivity (`s -> m -> t`),
    strict order preservation, and Gaussian 2-Wasserstein Monge optimal transport optimality
    (unique minimum at correlation `rho = 1`, exact gap `4 sigma_s sigma_t` vs flipped slope), and
    proves **Verbatim Erratum 3** (Doloris's verbatim Eq. 4 integrand `dx/dt = eps*(t, x)` AND
    Eqs. 15-16 unconverted `dx/dt = x_0*(t, x)` both destroy standard Gaussian `N(0, 1)`
    stationarity on `alpha(t) = 1 - t`, inflating latent variance from `1` to `exp(4/3) > 3.7`). -/
theorem solution_ddib_pfode_bridge_ot_and_erratum3 :
    -- (3a) Exact HasDerivAt solution of VP PF-ODE for arbitrary Gaussian N(mu, sigma_0^2)
    (∀ (αbar : ℝ → ℝ) (αbar' μ σ0 z t : ℝ),
      HasDerivAt αbar αbar' t → 0 < αbar t → αbar t < 1 → 0 < σ0 →
      HasDerivAt (pfOdeTraj αbar μ σ0 z)
        (pfOdeDrift (αbar t) αbar'
          (gaussEpsStar (αbar t) μ σ0 (pfOdeTraj αbar μ σ0 z t))
          (pfOdeTraj αbar μ σ0 z t)) t) ∧
    -- (3b) Stationary standard Gaussian N(0, 1) has identically zero true PF-ODE drift
    (∀ αbar αbar' x : ℝ, 0 < αbar → αbar < 1 →
      pfOdeDrift αbar αbar' (gaussEpsStar αbar 0 1 x) x = 0) ∧
    -- (3c) Exact DDIB cycle consistency, identity bridge, and group transitivity
    (∀ μs σs μt σt xs : ℝ, σs ≠ 0 → σt ≠ 0 →
      ddibBridge μt σt μs σs (ddibBridge μs σs μt σt xs) = xs) ∧
    (∀ μ σ x : ℝ, σ ≠ 0 → ddibBridge μ σ μ σ x = x) ∧
    (∀ μs σs μm σm μt σt xs : ℝ, σs ≠ 0 → σm ≠ 0 →
      ddibBridge μm σm μt σt (ddibBridge μs σs μm σm xs) = ddibBridge μs σs μt σt xs) ∧
    -- (3d) Exact Gaussian 2-Wasserstein Monge Optimal Transport optimality of DDIB bridge
    (∀ μs σs μt σt ρ : ℝ, 0 < σs → 0 < σt → ρ ≤ 1 →
      gaussianW2Sq μs σs μt σt ≤ gaussianCouplingCost μs σs μt σt ρ ∧
      (gaussianCouplingCost μs σs μt σt ρ = gaussianW2Sq μs σs μt σt ↔ ρ = 1)) ∧
    (∀ μs σs μt σt : ℝ, 0 < σs → 0 < σt →
      gaussianCouplingCost μs σs μt σt (-1) - gaussianW2Sq μs σs μt σt = 4 * σs * σt) ∧
    -- (3e) Verbatim Erratum 3: Eq. 4 ODE and Eqs. 15-16 ODE both inflate N(0,1) variance to exp(4/3) > 3.7
    (∀ x0 t : ℝ, 0 < t → t < 1 →
      HasDerivAt (eq4ErratumTraj x0) (gaussEpsStar (1 - t) 0 1 (eq4ErratumTraj x0 t)) t) ∧
    (∀ x0 : ℝ, eq4ErratumTraj x0 0 = x0 ∧
      (eq4ErratumTraj x0 1) ^ 2 = Real.exp ((4 : ℝ) / 3) * x0 ^ 2 ∧
      (37 : ℝ) / 10 < Real.exp ((4 : ℝ) / 3)) ∧
    (∀ x0 t : ℝ, 0 < t → t < 1 →
      HasDerivAt (eq15ErratumTraj x0) (stdGaussX0Star (1 - t) (eq15ErratumTraj x0 t)) t) ∧
    (∀ x0 : ℝ, eq15ErratumTraj x0 0 = x0 ∧
      (eq15ErratumTraj x0 1) ^ 2 = Real.exp ((4 : ℝ) / 3) * x0 ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro αbar αbar' μ σ0 z t hα hα0 hα1 hσ0
    have hv_pos : 0 < gaussVar (αbar t) σ0 := by
      unfold gaussVar
      have h1 : 0 < 1 - αbar t := by linarith
      have hsq : 0 < σ0 ^ 2 := sq_pos_of_pos hσ0
      nlinarith
    have hv_deriv : HasDerivAt (fun s => gaussVar (αbar s) σ0) (αbar' * (σ0 ^ 2 - 1)) t := by
      unfold gaussVar
      have h1 : HasDerivAt (fun s => αbar s * σ0 ^ 2) (αbar' * σ0 ^ 2) t :=
        hα.mul_const (σ0 ^ 2)
      have h2 : HasDerivAt (fun s => 1 - αbar s) (-αbar') t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hα
      refine (h1.fun_add h2).congr_deriv ?_
      ring
    have hsq_α : HasDerivAt (fun s => Real.sqrt (αbar s)) (αbar' / (2 * Real.sqrt (αbar t))) t := by
      have h := (Real.hasDerivAt_sqrt (ne_of_gt hα0)).comp t hα
      refine h.congr_deriv ?_
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hα0)]
    have hsq_v : HasDerivAt (fun s => Real.sqrt (gaussVar (αbar s) σ0))
        ((αbar' * (σ0 ^ 2 - 1)) / (2 * Real.sqrt (gaussVar (αbar t) σ0))) t := by
      have h := (Real.hasDerivAt_sqrt (ne_of_gt hv_pos)).comp t hv_deriv
      refine h.congr_deriv ?_
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hv_pos)]
    have htraj : HasDerivAt (pfOdeTraj αbar μ σ0 z)
        ((αbar' / (2 * Real.sqrt (αbar t))) * μ +
          ((αbar' * (σ0 ^ 2 - 1)) / (2 * Real.sqrt (gaussVar (αbar t) σ0))) * z) t := by
      unfold pfOdeTraj
      exact (hsq_α.mul_const μ).fun_add (hsq_v.mul_const z)
    refine htraj.congr_deriv ?_
    unfold pfOdeDrift gaussEpsStar pfOdeTraj
    have h1α : 0 < 1 - αbar t := by linarith
    have hs1 : Real.sqrt (1 - αbar t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1α)
    have hsα : Real.sqrt (αbar t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hα0)
    have hsv : Real.sqrt (gaussVar (αbar t) σ0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hv_pos)
    have hdiff_v : gaussVar (αbar t) σ0 - 1 = αbar t * (σ0 ^ 2 - 1) := by
      unfold gaussVar
      ring
    have heps_div :
        (Real.sqrt (1 - αbar t) / gaussVar (αbar t) σ0 *
          (Real.sqrt (αbar t) * μ + Real.sqrt (gaussVar (αbar t) σ0) * z - Real.sqrt (αbar t) * μ)) /
          Real.sqrt (1 - αbar t) =
        (Real.sqrt (gaussVar (αbar t) σ0) * z) / gaussVar (αbar t) σ0 := by
      field_simp [hs1, ne_of_gt hv_pos]
      ring
    rw [heps_div]
    have hinner :
        Real.sqrt (αbar t) * μ + Real.sqrt (gaussVar (αbar t) σ0) * z -
          Real.sqrt (gaussVar (αbar t) σ0) * z / gaussVar (αbar t) σ0 =
        Real.sqrt (αbar t) * μ +
          (gaussVar (αbar t) σ0 - 1) * Real.sqrt (gaussVar (αbar t) σ0) * z /
            gaussVar (αbar t) σ0 := by
      field_simp [ne_of_gt hv_pos]
      ring
    rw [hinner, hdiff_v]
    have hcancel_v :
        αbar t * (σ0 ^ 2 - 1) * Real.sqrt (gaussVar (αbar t) σ0) * z / gaussVar (αbar t) σ0 =
        αbar t * (σ0 ^ 2 - 1) * z / Real.sqrt (gaussVar (αbar t) σ0) := by
      have hsq : Real.sqrt (gaussVar (αbar t) σ0) ^ 2 = gaussVar (αbar t) σ0 :=
        Real.sq_sqrt (le_of_lt hv_pos)
      field_simp [ne_of_gt hv_pos, hsv]
      rw [hsq]
      ring
    rw [hcancel_v]
    have hcancel_α :
        αbar' / (2 * αbar t) * (Real.sqrt (αbar t) * μ +
          αbar t * (σ0 ^ 2 - 1) * z / Real.sqrt (gaussVar (αbar t) σ0)) =
        αbar' / (2 * Real.sqrt (αbar t)) * μ +
          αbar' * (σ0 ^ 2 - 1) / (2 * Real.sqrt (gaussVar (αbar t) σ0)) * z := by
      have hsq : Real.sqrt (αbar t) ^ 2 = αbar t := Real.sq_sqrt (le_of_lt hα0)
      set sα : ℝ := Real.sqrt (αbar t)
      set sv : ℝ := Real.sqrt (gaussVar (αbar t) σ0)
      field_simp [ne_of_gt hα0, hsα, hsv]
      rw [← hsq]
      ring
    exact hcancel_α.symm
  · intro αbar αbar' x hα0 hα1
    unfold pfOdeDrift gaussEpsStar gaussVar
    have h1α : 0 < 1 - αbar := by linarith
    have hs1 : Real.sqrt (1 - αbar) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1α)
    have hgv : αbar * (1 : ℝ) ^ 2 + (1 - αbar) = 1 := by ring
    rw [hgv]
    field_simp [hs1]
    ring
  · intro μs σs μt σt xs hσs hσt
    unfold ddibBridge ddibDecode ddibEncode
    field_simp [hσs, hσt]
    ring
  · intro μ σ x hσ
    unfold ddibBridge ddibDecode ddibEncode
    field_simp [hσ]
    ring
  · intro μs σs μm σm μt σt xs hσs hσm
    unfold ddibBridge ddibDecode ddibEncode
    field_simp [hσs, hσm]
    ring
  · intro μs σs μt σt ρ hσs hσt hρ
    unfold gaussianW2Sq gaussianCouplingCost
    have hgap :
        ((μt - μs) ^ 2 + σs ^ 2 + σt ^ 2 - 2 * ρ * σs * σt) -
        ((μt - μs) ^ 2 + (σt - σs) ^ 2) = 2 * (1 - ρ) * σs * σt := by
      ring
    have hnn : 0 ≤ 2 * (1 - ρ) * σs * σt := by
      have h1ρ : 0 ≤ 1 - ρ := by linarith
      positivity
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hzero : 2 * (1 - ρ) * σs * σt = 0 := by linarith
      have hpos_prod : 0 < 2 * σs * σt := by positivity
      have h1ρ : 1 - ρ = 0 := by
        have hrew : (1 - ρ) * (2 * σs * σt) = 0 := by linarith
        exact (mul_eq_zero.mp hrew).resolve_right (ne_of_gt hpos_prod)
      linarith
    · intro hρ1
      rw [hρ1]
      ring
  · intro μs σs μt σt _ _
    unfold gaussianCouplingCost gaussianW2Sq
    ring
  · intro x0 t ht0 _
    have hsqrt_t : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
      have h := Real.hasDerivAt_sqrt (ne_of_gt ht0)
      refine h.congr_deriv ?_
      ring
    have hexp_arg : HasDerivAt (fun s => ((2 : ℝ) / 3) * s * Real.sqrt s) (Real.sqrt t) t := by
      have hlin : HasDerivAt (fun s => ((2 : ℝ) / 3) * s) ((2 : ℝ) / 3) t := by
        simpa using (hasDerivAt_id t).const_mul ((2 : ℝ) / 3)
      have hmul := hlin.mul hsqrt_t
      refine hmul.congr_deriv ?_
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (le_of_lt ht0)
      have hst : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht0)
      field_simp [hst]
      nlinarith
    have htraj : HasDerivAt (eq4ErratumTraj x0)
        (x0 * (Real.exp (((2 : ℝ) / 3) * t * Real.sqrt t) * Real.sqrt t)) t := by
      unfold eq4ErratumTraj
      exact hexp_arg.exp.const_mul x0
    refine htraj.congr_deriv ?_
    unfold gaussEpsStar gaussVar eq4ErratumTraj
    have h1 : 1 - (1 - t) = t := by ring
    have h2 : (1 - t) * (1 : ℝ) ^ 2 + (1 - (1 - t)) = 1 := by ring
    rw [h2, h1]
    ring
  · intro x0
    refine ⟨?_, ?_, exp_four_thirds_gt_37_tenths⟩
    · unfold eq4ErratumTraj
      simp
    · unfold eq4ErratumTraj
      rw [Real.sqrt_one, mul_one, mul_one, mul_pow, ← Real.exp_nat_mul]
      have h : (2 : ℕ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 := by norm_num
      rw [h]
      ring
  · intro x0 t _ ht1
    have h1t : 0 < 1 - t := by linarith
    have hsub_d : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hsqrt_1t : HasDerivAt (fun s => Real.sqrt (1 - s)) (-1 / (2 * Real.sqrt (1 - t))) t := by
      have h := (Real.hasDerivAt_sqrt (ne_of_gt h1t)).comp t hsub_d
      refine h.congr_deriv ?_
      field_simp [ne_of_gt (Real.sqrt_pos.mpr h1t)]
    have hexp_arg : HasDerivAt (fun s => ((2 : ℝ) / 3) * (1 - (1 - s) * Real.sqrt (1 - s)))
        (Real.sqrt (1 - t)) t := by
      have hprod := hsub_d.mul hsqrt_1t
      have hneg := (hasDerivAt_const t (1 : ℝ)).fun_sub hprod
      have hscaled := hneg.const_mul ((2 : ℝ) / 3)
      refine hscaled.congr_deriv ?_
      have hsq : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
        Real.mul_self_sqrt (le_of_lt h1t)
      have hst : Real.sqrt (1 - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1t)
      field_simp [hst]
      nlinarith
    have htraj : HasDerivAt (eq15ErratumTraj x0)
        (x0 * (Real.exp (((2 : ℝ) / 3) * (1 - (1 - t) * Real.sqrt (1 - t))) *
          Real.sqrt (1 - t))) t := by
      unfold eq15ErratumTraj
      exact hexp_arg.exp.const_mul x0
    refine htraj.congr_deriv ?_
    unfold stdGaussX0Star eq15ErratumTraj
    ring
  · intro x0
    constructor
    · unfold eq15ErratumTraj
      simp
    · unfold eq15ErratumTraj
      simp only [sub_self, Real.sqrt_zero, mul_zero, sub_zero, mul_one]
      rw [mul_pow, ← Real.exp_nat_mul]
      have h : (2 : ℕ) * ((2 : ℝ) / 3) = (4 : ℝ) / 3 := by norm_num
      rw [h]
      ring

/-! ### Suite 4: Sparsity Masking Operator, Normalized Masked MSE & Verbatim Erratum 4 -/

/-- **Suite 4 (`Eqs. 9, 10, 13, 17` & Verbatim Erratum 4)**:
    Proves exact idempotence and `[0, 1]` projection bounds of `sparsityMask` (`Eq. 10`), exact
    zero-gradient invariance of `maskedMSE` (`Eqs. 9, 13`) to arbitrary prediction values on
    silent genes, exact sparsity dominance ratio `maskedMSE = (d / k) * unmaskedMSE = (1 / (1 - s)) * unmaskedMSE`
    on expressed-gene errors (`10x` at `90%` sparsity), exact zero-collapse dilution identity
    `unmaskedMSE S x 0 = (k / d) * maskedMSE S x 0`, exact Hurdle rescaling round-trip (`Eq. 17`),
    and **Verbatim Erratum 4** (exact `0/0` division-by-zero singularity of unregularized `Eqs. 9 & 13`
    on all-zero cells `x_0 = 0`, contrasted with `eps`-regularized `maskedMSEReg`). -/
theorem solution_sparsity_mask_loss_and_erratum4 :
    -- (4a) Exact idempotence and binary projection of M_i (Eq. 10)
    (∀ {ι : Type*} (x : ι → ℝ) (i : ι),
      sparsityMask x i * sparsityMask x i = sparsityMask x i ∧
      0 ≤ sparsityMask x i ∧ sparsityMask x i ≤ 1) ∧
    -- (4b) Zero-gradient invariance on silent genes (M_i = 0 drops out completely)
    (∀ {ι : Type*} (S : Finset ι) (x xhat1 xhat2 : ι → ℝ),
      (∀ i ∈ S, x i ≠ 0 → xhat1 i = xhat2 i) →
      maskedMSE S x xhat1 = maskedMSE S x xhat2) ∧
    -- (4c) Exact sparsity dominance ratio maskedMSE / unmaskedMSE = d / k on supported errors
    (∀ {ι : Type*} (S : Finset ι) (x xhat : ι → ℝ),
      0 < maskSupportCount S x →
      (∀ i ∈ S, x i = 0 → xhat i = 0) →
      maskedMSE S x xhat = ((S.card : ℝ) / maskSupportCount S x) * unmaskedMSE S x xhat) ∧
    -- (4d) Exact zero-collapse dilution: unmaskedMSE(0) = (k / d) * maskedMSE(0)
    (∀ {ι : Type*} (S : Finset ι) (x : ι → ℝ),
      S.Nonempty → 0 < maskSupportCount S x →
      unmaskedMSE S x (fun _ => 0) =
        (maskSupportCount S x / (S.card : ℝ)) * maskedMSE S x (fun _ => 0)) ∧
    -- (4e) Exact Hurdle inference rescaling round-trip (Eq. 17)
    (∀ {ι : Type*} (x : ι → ℝ) (xmax : ℝ) (i : ι), xmax ≠ 0 →
      hurdlePred (sparsityMask x) (fun j => x j / xmax) xmax i = x i) ∧
    -- (4f) Verbatim Erratum 4: all-zero cell hits exact 0/0 singularity in Eqs. 9 & 13,
    -- resolved with strictly positive denominator by eps-regularized maskedMSEReg
    (∀ {ι : Type*} (S : Finset ι) (x xhat : ι → ℝ),
      (∀ i ∈ S, x i = 0) →
      maskedSqErr S x xhat = 0 ∧ maskSupportCount S x = 0 ∧
      (∀ ε : ℝ, 0 < ε → 0 < maskSupportCount S x + ε ∧ maskedMSEReg S ε x xhat = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι x i
    unfold sparsityMask
    split_ifs <;> norm_num
  · intro ι S x xhat1 xhat2 hagree
    unfold maskedMSE maskedSqErr
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    unfold sparsityMask
    by_cases hx : x i ≠ 0
    · rw [if_pos hx, one_mul, one_mul, hagree i hi hx]
    · rw [if_neg hx, zero_mul, zero_mul]
  · intro ι S x xhat hk hsupp
    unfold maskedMSE unmaskedMSE maskedSqErr
    have hsum :
        ∑ i ∈ S, (sparsityMask x i * (x i - xhat i)) ^ 2 =
        ∑ i ∈ S, (x i - xhat i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold sparsityMask
      by_cases hx : x i ≠ 0
      · simp [hx]
      · push Not at hx
        simp [hx, hsupp i hi hx]
    rw [hsum]
    have hcard_pos : 0 < (S.card : ℝ) := by
      have hne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        unfold maskSupportCount at hk
        rw [hempty] at hk
        simp at hk
      exact Nat.cast_pos.mpr hne.card_pos
    field_simp [ne_of_gt hk, ne_of_gt hcard_pos]
  · intro ι S x hne hk
    have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hsum :
        ∑ i ∈ S, (sparsityMask x i * (x i - 0)) ^ 2 =
        ∑ i ∈ S, (x i - 0) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      unfold sparsityMask
      by_cases hx : x i ≠ 0
      · simp [hx]
      · push Not at hx
        simp [hx]
    unfold unmaskedMSE maskedMSE maskedSqErr
    rw [hsum]
    field_simp [ne_of_gt hk, ne_of_gt hcard_pos]
  · intro ι x xmax i hxmax
    unfold hurdlePred sparsityMask
    by_cases hx : x i ≠ 0
    · rw [if_pos hx, one_mul]
      field_simp [hxmax]
    · push Not at hx
      simp [hx]
  · intro ι S x xhat hallzero
    have hsq : maskedSqErr S x xhat = 0 := by
      unfold maskedSqErr
      apply Finset.sum_eq_zero
      intro i hi
      unfold sparsityMask
      simp [hallzero i hi]
    have hcnt : maskSupportCount S x = 0 := by
      unfold maskSupportCount
      apply Finset.sum_eq_zero
      intro i hi
      unfold sparsityMask
      simp [hallzero i hi]
    refine ⟨hsq, hcnt, ?_⟩
    intro ε hε
    refine ⟨by linarith, ?_⟩
    unfold maskedMSEReg
    rw [hsq, hcnt, zero_add, zero_div]

/-! ### Suite 5: Mask Model BCE, Coherent Thresholded Sampling & Verbatim Errata 5 & 6 -/

/-- **Suite 5 (`Eqs. 14, 23-28` & Verbatim Errata 5 & 6)**:
    Proves the exact proper scoring rule / Gibbs-KL decomposition of gene-indexed binary cross-
    entropy (`Eq. 14`), **Verbatim Erratum 5** (Eq. 14's missing gene subscript `i`, read as a
    uniform scalar predictor `p`, is uniquely minimized at `qbar` and incurs a strictly positive
    Jensen/KL excess loss whenever gene activation probabilities are heterogeneous), coherent
    thresholded mask sampling (`Eqs. 23-28`) well-definedness, binary output preservation, exact
    interior pairwise co-expression preservation vs `N`-fold total count variance collapse under
    independent Bernoulli sampling (`Eq. 23`), **Verbatim Erratum 6a** (empty unseen-condition
    training subset `D_cond = empty` forces `S' = empty` with zero cardinality in `Eq. 25`), and
    **Verbatim Erratum 6b** (hard-clamping marginal bias and variance collapse in `Eq. 27` even
    for perfectly calibrated reference marginals). -/
theorem solution_mask_model_bce_coherent_sampling_and_erratum5_6 :
    -- (5a) Exact Gibbs / KL decomposition & strict proper scoring rule for corrected Eq. 14
    (∀ q p : ℝ, 0 < q → q < 1 → 0 < p → p < 1 →
      bernCE q p = bernEntropy q + bernKL q p ∧
      bernEntropy q ≤ bernCE q p ∧
      (p ≠ q → bernEntropy q < bernCE q p)) ∧
    -- (5b) Verbatim Erratum 5: Unindexed literal Eq. 14 scalar predictor identity & strict Jensen/KL gap
    (∀ {ι : Type*} (S : Finset ι) (q : ι → ℝ) (p : ℝ),
      S.Nonempty → 0 < p → p < 1 →
      (∀ i ∈ S, 0 < q i ∧ q i < 1) →
      let qbar := (∑ i ∈ S, q i) / (S.card : ℝ)
      maskScalarBCE S q p = bernEntropy qbar + bernKL qbar p ∧
      maskScalarBCE S q qbar - maskGeneBCE S q q =
        (∑ i ∈ S, bernKL (q i) qbar) / (S.card : ℝ) ∧
      ((∃ i ∈ S, ∃ j ∈ S, q i ≠ q j) →
        maskGeneBCE S q q < maskScalarBCE S q qbar)) ∧
    -- (5c) Coherent thresholded mask sampling (Eqs. 27-28): mutual exclusivity, binary output,
    -- interior identity, and N-fold count variance collapse of independent Bernoulli (Eq. 23)
    (∀ δl δh p mTilde : ℝ, δl < δh →
      ¬(δh ≤ p ∧ p ≤ δl) ∧
      ((mTilde = 0 ∨ mTilde = 1) →
        coherentMaskUpdate δl δh p mTilde = 0 ∨ coherentMaskUpdate δl δh p mTilde = 1) ∧
      (δl < p → p < δh → coherentMaskUpdate δl δh p mTilde = mTilde)) ∧
    (∀ (N : ℝ) (p : ℝ), 1 < N → 0 < p → p < 1 →
      N * (p * (1 - p)) < N ^ 2 * (p * (1 - p))) ∧
    -- (5d) Verbatim Erratum 6a: Empty unseen-condition set D_cond = empty forces S' = empty (card = 0)
    (∀ {α : Type*} (S' : Finset α), S' ⊆ (∅ : Finset α) → S' = ∅ ∧ S'.card = 0) ∧
    -- (5e) Verbatim Erratum 6b: Hard-threshold clamping bias & variance collapse even when q = p
    (∀ δl δh p : ℝ, 0 < δl → δl < δh → δh < 1 →
      (0 < p → p ≤ δl →
        coherentMarginalProb δl δh p p = 0 ∧
        |p - coherentMarginalProb δl δh p p| = p ∧
        0 < p * (1 - p)) ∧
      (δh ≤ p → p < 1 →
        coherentMarginalProb δl δh p p = 1 ∧
        |p - coherentMarginalProb δl δh p p| = 1 - p ∧
        0 < p * (1 - p))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q p hq0 hq1 hp0 hp1
    have h1q : 0 < 1 - q := by linarith
    have h1p : 0 < 1 - p := by linarith
    have hdecomp : bernCE q p = bernEntropy q + bernKL q p := by
      unfold bernEntropy bernCE bernKL
      rw [Real.log_div (ne_of_gt hq0) (ne_of_gt hp0),
          Real.log_div (ne_of_gt h1q) (ne_of_gt h1p)]
      ring
    have hkl_nn := bernKL_nonneg hq0 hq1 hp0 hp1
    refine ⟨hdecomp, by linarith, ?_⟩
    intro hne
    have hkl_pos := bernKL_pos_of_ne hq0 hq1 hp0 hp1 hne
    linarith
  · intro ι S q p hne hp0 hp1 hq
    dsimp only
    set qbar : ℝ := (∑ i ∈ S, q i) / (S.card : ℝ)
    have hcard_pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hqbar0 : 0 < qbar := by
      apply div_pos _ hcard_pos
      exact Finset.sum_pos (fun i hi => (hq i hi).1) hne
    have hqbar1 : qbar < 1 := by
      rw [div_lt_one hcard_pos]
      have hlt : ∑ i ∈ S, q i < ∑ _i ∈ S, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hne (fun i hi => (hq i hi).2)
      simpa using hlt
    have h1qbar : 0 < 1 - qbar := by linarith
    have h1p : 0 < 1 - p := by linarith
    have hscalar_eq : maskScalarBCE S q p = bernCE qbar p := by
      unfold maskScalarBCE bernCE
      have hsum_1mq : ∑ i ∈ S, (1 - q i) = (S.card : ℝ) - ∑ i ∈ S, q i := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_ce :
          ∑ i ∈ S, -(q i * Real.log p + (1 - q i) * Real.log (1 - p)) =
          -((∑ i ∈ S, q i) * Real.log p + ((S.card : ℝ) - ∑ i ∈ S, q i) * Real.log (1 - p)) := by
        rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            hsum_1mq]
      rw [hsum_ce]
      have hqbar_mul : ∑ i ∈ S, q i = qbar * (S.card : ℝ) :=
        (div_mul_cancel₀ (∑ i ∈ S, q i) (ne_of_gt hcard_pos)).symm
      rw [hqbar_mul]
      have hfac :
          -(qbar * (S.card : ℝ) * Real.log p + ((S.card : ℝ) - qbar * (S.card : ℝ)) * Real.log (1 - p)) =
          -(qbar * Real.log p + (1 - qbar) * Real.log (1 - p)) * (S.card : ℝ) := by
        ring
      rw [hfac, mul_div_cancel_right₀ _ (ne_of_gt hcard_pos)]
    have hdecomp_p : bernCE qbar p = bernEntropy qbar + bernKL qbar p := by
      unfold bernEntropy bernCE bernKL
      rw [Real.log_div (ne_of_gt hqbar0) (ne_of_gt hp0),
          Real.log_div (ne_of_gt h1qbar) (ne_of_gt h1p)]
      ring
    have hgap_eq :
        maskScalarBCE S q qbar - maskGeneBCE S q q =
        (∑ i ∈ S, bernKL (q i) qbar) / (S.card : ℝ) := by
      unfold maskScalarBCE maskGeneBCE
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      unfold bernCE bernKL
      have hqi0 : 0 < q i := (hq i hi).1
      have h1qi : 0 < 1 - q i := by linarith [(hq i hi).2]
      rw [Real.log_div (ne_of_gt hqi0) (ne_of_gt hqbar0),
          Real.log_div (ne_of_gt h1qi) (ne_of_gt h1qbar)]
      ring
    refine ⟨by rw [hscalar_eq, hdecomp_p], hgap_eq, ?_⟩
    intro ⟨i0, hi0, j0, hj0, hne_ij⟩
    have hdiff_pos : 0 < (∑ i ∈ S, bernKL (q i) qbar) / (S.card : ℝ) := by
      apply div_pos _ hcard_pos
      have hex_ne : ∃ k ∈ S, qbar ≠ q k := by
        by_cases h1 : qbar ≠ q i0
        · exact ⟨i0, hi0, h1⟩
        · push Not at h1
          exact ⟨j0, hj0, fun h2 => hne_ij (h1.symm.trans h2)⟩
      obtain ⟨k0, hk0, hne_k⟩ := hex_ne
      have hnn_all : ∀ i ∈ S, 0 ≤ bernKL (q i) qbar :=
        fun i hi => bernKL_nonneg (hq i hi).1 (hq i hi).2 hqbar0 hqbar1
      have hpos_k0 : 0 < bernKL (q k0) qbar :=
        bernKL_pos_of_ne (hq k0 hk0).1 (hq k0 hk0).2 hqbar0 hqbar1 hne_k
      have hle := Finset.single_le_sum hnn_all hk0
      linarith
    linarith
  · intro δl δh p mTilde hlt
    refine ⟨by intro ⟨h1, h2⟩; linarith, ?_, ?_⟩
    · intro hm
      unfold coherentMaskUpdate
      split_ifs
      · right; rfl
      · left; rfl
      · exact hm
    · intro h1 h2
      unfold coherentMaskUpdate
      have hnh : ¬(δh ≤ p) := not_le.mpr h2
      have hnl : ¬(p ≤ δl) := not_le.mpr h1
      simp [hnh, hnl]
  · intro N p hN hp0 hp1
    have hv : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
    have hN2 : N < N ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hN2 hv
  · intro α S' hsub
    have hempty : S' = ∅ := Finset.subset_empty.mp hsub
    exact ⟨hempty, by rw [hempty]; rfl⟩
  · intro δl δh p hδl0 hlt hδh1
    refine ⟨?_, ?_⟩
    · intro hp0 hp_le
      have hnh : ¬(δh ≤ p) := not_le.mpr (lt_of_le_of_lt hp_le hlt)
      have hval : coherentMarginalProb δl δh p p = 0 := by
        unfold coherentMarginalProb
        simp [hnh, hp_le]
      rw [hval, sub_zero, abs_of_pos hp0]
      exact ⟨rfl, rfl, mul_pos hp0 (by linarith)⟩
    · intro hp_ge hp1
      have hval : coherentMarginalProb δl δh p p = 1 := by
        unfold coherentMarginalProb
        simp [hp_ge]
      rw [hval]
      have habs : |p - 1| = 1 - p := by
        rw [abs_of_neg (by linarith)]
        ring
      exact ⟨rfl, habs, mul_pos (by linarith) (by linarith)⟩

/-! ### Suite 6: Curse-of-Dimensionality SNR Dilution & Latent-Reuse Computational Cost -/

/-- **Suite 6 (`Eqs. 18, 19`, `Appendix A.4-A.5`)**:
    Proves the exact Curse-of-Dimensionality SNR dilution criterion (`Eq. 18`), exact `O(1/G)`
    Relative SNR decay under pure-noise gene expansion (`Eq. 19`), exact balanced ANOVA total-
    variance decomposition `totalVar = betweenVar + withinVar`, and Appendix A.4 computational cost
    theorems (exact reuse speedup threshold `costReuse < costNaive <-> m < k * n`, asymptotic
    speedup ratio `(N + 1) / (2 N + 1) > 1/2`, and exact standard-diffusion overhead ratio
    `1 + 1/N + m/(k*n)` evaluating to `103/100` at Doloris's `N = 50` DDIM steps). -/
theorem solution_curse_of_dim_snr_and_computational_cost :
    -- (6a) Exact SNR dilution threshold criterion (Eq. 18)
    (∀ B1 W1 Badd Wadd ε : ℝ, 0 ≤ B1 → 0 ≤ W1 → 0 ≤ Badd → 0 < Wadd → 0 < ε →
      (panelSNR (B1 + Badd) (W1 + Wadd) ε < panelSNR B1 W1 ε ↔
        Badd / Wadd < panelSNR B1 W1 ε)) ∧
    -- (6b) Exact pure-noise Relative SNR O(1/G) decay (Eq. 19)
    (∀ B1 W1 G w ε : ℝ, 0 < B1 → 0 ≤ W1 → 0 < G → 0 < w → 0 < ε →
      relativeSNR B1 (W1 + G * w) B1 W1 ε = (W1 + ε) / (W1 + G * w + ε) ∧
      relativeSNR B1 (W1 + G * w) B1 W1 ε < 1) ∧
    -- (6c) Exact balanced ANOVA total-variance decomposition (between + within = total)
    (∀ {γ κ : Type*} (C : Finset γ) (M : Finset κ) (x : γ → κ → ℝ),
      C.Nonempty → M.Nonempty →
      let μc : γ → ℝ := fun c => (∑ j ∈ M, x c j) / (M.card : ℝ)
      let μall : ℝ := (∑ c ∈ C, μc c) / (C.card : ℝ)
      (∑ c ∈ C, ∑ j ∈ M, (x c j - μall) ^ 2) / ((C.card : ℝ) * (M.card : ℝ)) =
        (∑ c ∈ C, (μc c - μall) ^ 2) / (C.card : ℝ) +
        (∑ c ∈ C, ∑ j ∈ M, (x c j - μc c) ^ 2) / ((C.card : ℝ) * (M.card : ℝ))) ∧
    -- (6d) Appendix A.4 exact latent-reuse speedup threshold and asymptotic ratios
    (∀ N k n m : ℝ, 0 < N → 0 < k → 0 < n → 0 < m →
      (costReuse N k n m < costNaive N k n ↔ m < k * n) ∧
      costReuse N k n m / costNaive N k n =
        (N + 1) / (2 * N + 1) + (m * N) / ((2 * N + 1) * k * n) ∧
      (1 : ℝ) / 2 < (N + 1) / (2 * N + 1) ∧
      costReuse N k n m / costStandardDiff N k n = 1 + 1 / N + m / (k * n)) ∧
    -- (6e) Concrete Doloris N = 50 DDIM steps benchmark overhead = 103/100 (3% over standard diffusion)
    (costReuse (witnessDoloris2025.ddimInfSteps : ℝ) 100 100 100 /
      costStandardDiff (witnessDoloris2025.ddimInfSteps : ℝ) 100 100 = (103 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro B1 W1 Badd Wadd ε _ hW1 _ hWadd hε
    unfold panelSNR
    have hd1 : 0 < W1 + ε := by linarith
    have hd2 : 0 < W1 + Wadd + ε := by linarith
    rw [div_lt_div_iff₀ hd2 hd1, div_lt_div_iff₀ hWadd hd1]
    constructor <;> intro h <;> nlinarith
  · intro B1 W1 G w ε hB1 hW1 hG hw hε
    unfold relativeSNR panelSNR
    have hd1 : 0 < W1 + ε := by linarith
    have hGw : 0 < G * w := mul_pos hG hw
    have hd2 : 0 < W1 + G * w + ε := by linarith
    have hrew : (B1 / (W1 + G * w + ε)) / (B1 / (W1 + ε)) = (W1 + ε) / (W1 + G * w + ε) := by
      field_simp [ne_of_gt hB1, ne_of_gt hd1, ne_of_gt hd2]
    refine ⟨hrew, ?_⟩
    rw [hrew, div_lt_one hd2]
    linarith
  · intro γ κ C M x _ hM
    dsimp only
    have hMpos : 0 < (M.card : ℝ) := Nat.cast_pos.mpr hM.card_pos
    have hinner : ∀ c ∈ C,
        ∑ j ∈ M, (x c j - (∑ c' ∈ C, (∑ j' ∈ M, x c' j') / (M.card : ℝ)) / (C.card : ℝ)) ^ 2 =
        (M.card : ℝ) *
          ((∑ j' ∈ M, x c j') / (M.card : ℝ) -
            (∑ c' ∈ C, (∑ j' ∈ M, x c' j') / (M.card : ℝ)) / (C.card : ℝ)) ^ 2 +
        ∑ j ∈ M, (x c j - (∑ j' ∈ M, x c j') / (M.card : ℝ)) ^ 2 := by
      intro c _
      set mc : ℝ := (∑ j' ∈ M, x c j') / (M.card : ℝ)
      set ma : ℝ := (∑ c' ∈ C, (∑ j' ∈ M, x c' j') / (M.card : ℝ)) / (C.card : ℝ)
      have hzero_cross : ∑ j ∈ M, (x c j - mc) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        dsimp only [mc]
        field_simp [ne_of_gt hMpos]
        ring
      have hexpand : ∀ j ∈ M,
          (x c j - ma) ^ 2 = (mc - ma) ^ 2 + 2 * (mc - ma) * (x c j - mc) + (x c j - mc) ^ 2 := by
        intro j _
        ring
      rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hzero_cross, mul_zero, add_zero]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum, add_div]
    congr 1
    rw [mul_comm ((C.card : ℝ)) ((M.card : ℝ)), mul_div_mul_left _ _ (ne_of_gt hMpos)]
  · intro N k n m hN hk hn _
    have h2N1 : 0 < 2 * N + 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold costReuse costNaive
      constructor <;> intro h <;> nlinarith
    · unfold costReuse costNaive
      field_simp [ne_of_gt h2N1, ne_of_gt hk, ne_of_gt hn]
      ring
    · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) h2N1]
      linarith
    · unfold costReuse costStandardDiff
      field_simp [ne_of_gt hN, ne_of_gt hk, ne_of_gt hn]
      ring
  · unfold costReuse costStandardDiff witnessDoloris2025
    norm_num

/-! ### Suite 7: Evaluation Metrics (`Eqs. 20, 21`) & Published Benchmark Witnesses (`Tables 1-2`) -/

/-- **Suite 7 (`Eqs. 20, 21`, `Tables 1-2`)**:
    Proves exact symmetry, zero self-distance, singleton distance, and intra-class diversity
    collapse penalty of Doloris's Euclidean Energy Distance (`Eq. 20`), proves the **bimodal
    collapse theorem** (`Sec. 4.3` & `Fig. 4`: mean-collapsed predictor `{(a+b)/2}` against bimodal
    target `{a, b}` achieves `mean-RMSE = 0` while BOTH `D_E = (b - a)/2 > 0` and `EMD = (b - a)/2 > 0`),
    proves the **marginal-EMD co-expression blindness theorem** (for correlated `{(0,0), (1,1)}`
    vs anti-correlated `{(0,1), (1,0)}` two-gene states, Doloris's coordinatewise `D_EMD = 0` while
    Doloris's `D_E = 2 - sqrt(2) > 0`), and verifies Doloris's concrete published Table 1 and
    Table 2 benchmark witnesses across Adamson, Norman double-gene, and sci-Plex3 unseen & OOD
    drug perturbations. -/
theorem solution_evaluation_metrics_edistance_emd_and_published_witnesses :
    -- (7a) Exact symmetry and self-zero of finite-sample Energy Distance (Eq. 20)
    (∀ {ι₁ ι₂ : Type*} {d : ℕ} (S : Finset ι₁) (T : Finset ι₂)
      (X : ι₁ → Fin d → ℝ) (Y : ι₂ → Fin d → ℝ),
      energyDistance S T X Y = energyDistance T S Y X) ∧
    (∀ {ι : Type*} {d : ℕ} (S : Finset ι) (X : ι → Fin d → ℝ),
      energyDistance S S X X = 0) ∧
    -- (7b) Exact singleton Energy Distance = 2 * ||x - y||_2
    (∀ {d : ℕ} (x y : Fin d → ℝ),
      energyDistance ({(0 : Fin 1)} : Finset (Fin 1)) ({(0 : Fin 1)} : Finset (Fin 1))
        (fun _ => x) (fun _ => y) = 2 * euclidDist x y) ∧
    -- (7c) Intra-class diversity collapse strictly increases E-distance at fixed inter-class term
    (∀ inter intraX1 intraX2 intraY : ℝ, intraX1 < intraX2 →
      2 * inter - intraX2 - intraY < 2 * inter - intraX1 - intraY) ∧
    -- (7d) Bimodal collapse theorem (Sec. 4.3 & Fig. 4): mean-RMSE = 0 yet D_E = EMD = (b - a)/2 > 0
    (∀ a b : ℝ, a < b →
      let mid := (a + b) / 2
      let X1 : Fin 1 → Fin 1 → ℝ := fun _ => vec1 mid
      let X2 : Fin 2 → Fin 1 → ℝ := fun _ => vec1 mid
      let Y2 : Fin 2 → Fin 1 → ℝ := fun i => if i = 0 then vec1 a else vec1 b
      |mid - (a + b) / 2| = 0 ∧
      energyDistance (Finset.univ : Finset (Fin 1)) (Finset.univ : Finset (Fin 2)) X1 Y2 =
        (b - a) / 2 ∧
      marginalEMDTwo X2 Y2 = (b - a) / 2 ∧
      0 < (b - a) / 2) ∧
    -- (7e) Marginal-EMD (Eq. 21) co-expression blindness vs E-distance (Eq. 20) exact separation
    (let Xanti : Fin 2 → Fin 2 → ℝ := fun i => if i = 0 then vec2 0 1 else vec2 1 0
     let Ycorr : Fin 2 → Fin 2 → ℝ := fun i => if i = 0 then vec2 0 0 else vec2 1 1
     marginalEMDTwo Xanti Ycorr = 0 ∧
     energyDistance (Finset.univ : Finset (Fin 2)) (Finset.univ : Finset (Fin 2)) Xanti Ycorr =
       2 - Real.sqrt 2 ∧
     0 < 2 - Real.sqrt 2) ∧
    -- (7f) Concrete published Table 1 & Table 2 benchmark witness consistency
    (witnessDoloris2025.adamsonDolorisRmseAll < witnessDoloris2025.adamsonBestBaseRmseAll ∧
     witnessDoloris2025.adamsonDolorisEdistAll < witnessDoloris2025.adamsonBestBaseEdistAll ∧
     witnessDoloris2025.adamsonDolorisEmdAll < witnessDoloris2025.adamsonBestBaseEmdAll ∧
     witnessDoloris2025.sciplexDolorisRmseAll < witnessDoloris2025.sciplexBestBaseRmseAll ∧
     witnessDoloris2025.sciplexDolorisEdistAll < witnessDoloris2025.sciplexBestBaseEdistAll ∧
     witnessDoloris2025.sciplexDolorisEmdAll < witnessDoloris2025.sciplexBestBaseEmdAll ∧
     witnessDoloris2025.normanSecondEdistAll - witnessDoloris2025.normanDolorisEdistAll =
       witnessDoloris2025.normanDeltaEdistAll ∧
     witnessDoloris2025.oodSecondEdistDE20 - witnessDoloris2025.oodDolorisEdistDE20 =
       witnessDoloris2025.oodDeltaEdistDE20 ∧
     witnessDoloris2025.oodSecondEmdDE20 - witnessDoloris2025.oodDolorisEmdDE20 =
       witnessDoloris2025.oodDeltaEmdDE20) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι₁ ι₂ d S T X Y
    unfold energyDistance
    have hinter :
        ∑ i ∈ S, ∑ j ∈ T, euclidDist (X i) (Y j) =
        ∑ j ∈ T, ∑ i ∈ S, euclidDist (Y j) (X i) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      exact euclidDist_symm (X i) (Y j)
    rw [hinter]
    ring
  · intro ι d S X
    unfold energyDistance
    ring
  · intro d x y
    unfold energyDistance
    simp [euclidDist_self]
  · intro inter intraX1 intraX2 intraY hlt
    linarith
  · intro a b hab
    dsimp only
    refine ⟨by simp, ?_, ?_, by linarith⟩
    · unfold energyDistance
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat,
        Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue]
      simp only [ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false]
      rw [euclidDist_self, euclidDist_self, euclidDist_self,
          euclidDist_fin1, euclidDist_fin1, euclidDist_fin1, euclidDist_fin1]
      have h1 : |(a + b) / 2 - a| = (b - a) / 2 := by
        rw [abs_of_pos (by linarith)]; ring
      have h2 : |(a + b) / 2 - b| = (b - a) / 2 := by
        rw [abs_of_neg (by linarith)]; ring
      have h3 : |a - b| = b - a := by
        rw [abs_of_neg (by linarith)]; ring
      have h4 : |b - a| = b - a := abs_of_pos (by linarith)
      rw [h1, h2, h3, h4]
      ring
    · unfold marginalEMDTwo emd1DTwo vec1
      simp only [Fin.sum_univ_one, Nat.cast_one, div_one, Fin.isValue,
        ite_true, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false,
        min_self, max_self]
      rw [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
      have h1 : |(a + b) / 2 - a| = (b - a) / 2 := by
        rw [abs_of_pos (by linarith)]; ring
      have h2 : |(a + b) / 2 - b| = (b - a) / 2 := by
        rw [abs_of_neg (by linarith)]; ring
      rw [h1, h2]
      ring
  · dsimp only
    have h01_00 : euclidDist (vec2 0 1) (vec2 0 0) = 1 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h01_11 : euclidDist (vec2 0 1) (vec2 1 1) = 1 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h10_00 : euclidDist (vec2 1 0) (vec2 0 0) = 1 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h10_11 : euclidDist (vec2 1 0) (vec2 1 1) = 1 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h01_10 : euclidDist (vec2 0 1) (vec2 1 0) = Real.sqrt 2 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h10_01 : euclidDist (vec2 1 0) (vec2 0 1) = Real.sqrt 2 := by
      rw [euclidDist_symm, h01_10]
    have h00_11 : euclidDist (vec2 0 0) (vec2 1 1) = Real.sqrt 2 := by
      unfold euclidDist vec2
      rw [Fin.sum_univ_two]
      norm_num
    have h11_00 : euclidDist (vec2 1 1) (vec2 0 0) = Real.sqrt 2 := by
      rw [euclidDist_symm, h00_11]
    refine ⟨?_, ?_, ?_⟩
    · unfold marginalEMDTwo emd1DTwo vec2
      rw [Fin.sum_univ_two]
      norm_num
    · unfold energyDistance
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
        Fin.sum_univ_two, Fin.isValue, ite_true, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false]
      rw [h01_00, h01_11, h10_00, h10_11,
          euclidDist_self, euclidDist_self, euclidDist_self, euclidDist_self,
          h01_10, h10_01, h00_11, h11_00]
      ring
    · have hlt : Real.sqrt 2 < 2 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      linarith
  · unfold witnessDoloris2025
    norm_num

end

end BioProblems.DualDiffusionDrugPerturbation
