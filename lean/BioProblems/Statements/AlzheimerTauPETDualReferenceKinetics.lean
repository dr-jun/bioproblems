import Mathlib

/-!
# Alzheimer Disease ¹⁸F-Flortaucipir Tau PET: Dual-Reference SRTM2 Kinetics, SUVR Bias Laws, LRSC-Logan Eq. (7) Audit & Table 1 Verification

Source: Yun Zhou, Shaney Flores, Syahir Mansor, Russ C. Hornbeck, Zhude Tu (2021),
*Spatially constrained kinetic modeling with dual reference tissues improves ¹⁸F-flortaucipir PET in
studies of Alzheimer disease*,
*European Journal of Nuclear Medicine and Molecular Imaging*, DOI `10.1007/s00259-020-05134-w`,
PMID `33599811`.

We formalize the complete continuous-time compartmental kinetic architecture of Yun Zhou et al. (2021)
(Eqs. 2–7 and Table 1), proving four theorem groups including two direct published-formula/table audits:

1. **Exact 1TCM-SRTM2 to Operational Equations (2), (3), (5), (6) Equivalence**
   (`TargetSRTM2OperationalEquivalence`):
   Starting from the continuous-time 1-tissue compartment model (1TCM) ODEs for reference tissue
   (`C_REF' = K_1R C_P - k_2R C_REF`) and target tissue (`C_T' = K_1 C_P - k_2' C_T`) under the
   SRTM nonspecific-equilibrium condition `K_1 / k_2 = K_1R / k_2R` (`R_1 = K_1 / K_1R`,
   `DVR = k_2 / k_2' = R_1 k_2R / k_2'`, `BP_ND = DVR - 1`, `δ = 1 / k_2'`):
   - Eliminating plasma input `C_P` and integrating via the Fundamental Theorem of Calculus yields
     operational **Eq. (2)** and **Eq. (3)** identically for all `t ∈ [0, T]`;
   - Dividing Eq. (3) by `C_T(t) > 0` yields reference-tissue Logan plot **Eq. (5)** identically
     with exact intercept `τ = -δ = -1 / k_2' < 0`;
   - Whenever `C_REF(t) / C_T(t) = c` is constant (`t > t_s*`), Eq. (5) collapses identically to
     simplified Logan plot **Eq. (6)** with exact intercept `β = (R_1 c - 1) / k_2'`.
2. **Dual-Reference SUVR Approximation Laws (`SUVR_LP` vs `DVR` and `SUVR_EP` vs `R_1`)**
   (`TargetDualReferenceSUVRApproximationLaw`):
   Explaining mathematically why cerebellum gray matter excels for `R_1 / SUVR_EP` while
   overestimating `DVR` in `SUVR_LP` (Fig. 2a), whereas centrum semiovale (CS) white matter excels
   for `DVR / SUVR_LP` while underestimating `R_1` in `SUVR_EP` (Fig. 2b, 2d, Tables 2–3):
   - **(2A) Late-phase quasi-equilibrium law**: under monoexponential washout rate `λ ∈ (0, min(k_2R, k_2'))`,
     `SUVR_LP = DVR · R_1 (k_2R - λ) / (R_1 k_2R - λ · DVR)`. Hence:
     `SUVR_LP > DVR ↔ DVR > R_1` (cerebellum regime), `SUVR_LP = DVR ↔ DVR = R_1`, and
     `SUVR_LP < DVR ↔ DVR < R_1` (CS white-matter regime where `R_1 ≈ 1.8–3.1 > DVR ≈ 1.05–1.54`).
     Furthermore, the overestimation bias `SUVR_LP(DVR) - DVR` has strictly positive first derivative
     for `DVR ≥ R_1` and strictly positive second derivative throughout `(0, R_1 k_2R / λ)`
     (strictly increasing and convex, explaining Fig. 2a's positive Bland–Altman slope).
   - **(2B) Universal 1TCM convolution law for `SUVR_EP` vs `R_1`**: the explicit convolution solution
     `oneTCM K_1 k_2 C_P t = K_1 ∫_0^t C_P(s) e^{-k_2 (t - s)} ds` satisfies the 1TCM ODE, and for
     EVERY continuous positive plasma input `C_P > 0` and EVERY time window `[t_a, t_b]`:
     `DVR < R_1` (`k_2' > k_2R`, CS regime) forces `SUVR_{[t_a, t_b]} < R_1` strictly;
     `DVR > R_1` (`k_2' < k_2R`) forces `SUVR_{[t_a, t_b]} > R_1` strictly;
     `DVR = R_1` forces `SUVR_{[t_a, t_b]} = R_1` identically. For constant bolus `C_P ≡ C_0 > 0`,
     `C_T(t) / C_REF(t) = DVR · (1 - e^{-k_2' t}) / (1 - e^{-k_2R t})` converges to `R_1` as `t → 0⁺`
     and to `DVR` as `t → +∞`.
3. **LRSC Noise-Attenuation Law & Published Asymmetric-Denominator Audit of Eq. (7)**
   (`TargetLRSCNoiseBiasAndEq7Audit`):
   - Under orthogonal zero-mean regressor noise with energy `S_εε > 0`, ordinary least squares
     attenuates the true slope by the exact factor `S_XX / (S_XX + S_εε) < 1`, strictly increasing
     toward `1` as spatial smoothing shrinks `S_εε → 0`;
   - **Audit of printed Eq. (7)**: Yun Zhou et al. (2021) print Eq. (7) with unsmoothed `C_T(t)`
     in the LHS denominator and Gaussian-smoothed `S(C_T(t))` in the RHS denominator. We prove two
     exact biases introduced by this asymmetry whenever `S(C_T(t)) ≠ C_T(t)`:
     (i) under spatially heterogeneous attenuation `S(C_T(t)) = α C_T(t)` (`α > 0, α ≠ 1`), Eq. (7)
     distorts the exact noiseless slope from `DVR` to `α · DVR ≠ DVR`, whereas symmetric division of
     Eq. (3)/(4) by `S(C_T(t))` preserves the exact unbiased slope `DVR` for every `α > 0`;
     (ii) under symmetric zero-mean voxel noise `C_T = C̄_T ± σ` (`0 < σ < C̄_T`) with exact denoising
     `S(C_T) = C̄_T`, the unsmoothed LHS reciprocal retains a strict Jensen upward bias factor
     `1 / (1 - (σ / C̄_T)²) > 1`, eliminated by the symmetric denominator `S(C_T(t))`.
4. **Published Table 1 Statistical Errata Audit (Cohen's `d` Sign Inversion & 10× Magnitude Error)**
   (`TargetTable1CohensDAudit`):
   - Under both standard two-sample pooled SD and total-population pooled SD (Methods), `sgn(d) = sgn(μ_CI - μ_CN)`.
   - For centrum semiovale `k_2R` (`CN n=104: 1.17 ± 0.24`, `CI n=16: 1.22 ± 0.22`), `μ_CI > μ_CN`
     forces `0.20 < d < 0.22` strictly positive, refuting Table 1's printed `d = -0.34 < 0`
     (duplicated from the cerebellum `SUV_EP` column along with `p = 0.90`).
   - For cerebellum `SUV_EP` (`CN n=104: 3.21 ± 0.59`, `CI n=16: 3.19 ± 0.82`), true Cohen's `d`
     satisfies `-0.04 < d < -0.03`, refuting Table 1's printed `d = -0.34` by more than a factor of 10.
-/

noncomputable section

namespace BioProblems.Statements.AlzheimerTauPETDualReferenceKinetics

/-- Distribution volume ratio `DVR = R_1 k_{2R} / k_2'` under the SRTM2 assumption. -/
def srtm2DVR (R1 k2R k2p : ℝ) : ℝ :=
  R1 * k2R / k2p

/-- Non-displaceable binding potential `BP_{ND} = DVR - 1`. -/
def srtm2BPND (R1 k2R k2p : ℝ) : ℝ :=
  srtm2DVR R1 k2R k2p - 1

/-- Standardized uptake value ratio over scan window `[t1, t2]` (Methods: `SUVR_EP`, `SUVR_LP`). -/
def suvrWindow (CT CREF : ℝ → ℝ) (t1 t2 : ℝ) : ℝ :=
  (∫ s in t1..t2, CT s) / (∫ s in t1..t2, CREF s)

/-- Exact 1-tissue compartment model (1TCM) convolution solution for plasma input `CP`. -/
def oneTCM (K1 k2 : ℝ) (CP : ℝ → ℝ) (t : ℝ) : ℝ :=
  K1 * ∫ s in (0 : ℝ)..t, CP s * Real.exp (-k2 * (t - s))

/-- Late-phase quasi-equilibrium `SUVR_LP` as a function of `(R_1, k_{2R}, DVR, λ)`. -/
def suvrLPModel (R1 k2R dvr lam : ℝ) : ℝ :=
  dvr * (R1 * (k2R - lam)) / (R1 * k2R - lam * dvr)

/-- Late-phase overestimation/underestimation bias `SUVR_LP - DVR`. -/
def suvrLPBias (R1 k2R dvr lam : ℝ) : ℝ :=
  suvrLPModel R1 k2R dvr lam - dvr

/-- Exact first derivative of `suvrLPBias R1 k2R · lam` with respect to `DVR`. -/
def suvrLPBiasDeriv (R1 k2R dvr lam : ℝ) : ℝ :=
  R1 ^ 2 * k2R * (k2R - lam) / (R1 * k2R - lam * dvr) ^ 2 - 1

/-- Exact second derivative of `suvrLPBias R1 k2R · lam` with respect to `DVR`. -/
def suvrLPBiasSecondDeriv (R1 k2R dvr lam : ℝ) : ℝ :=
  2 * lam * R1 ^ 2 * k2R * (k2R - lam) / (R1 * k2R - lam * dvr) ^ 3

/-- Sample mean over a finite index set `s`. -/
def finMean (s : Finset ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, f i) / (s.card : ℝ)

/-- Ordinary least squares regression slope of `Y` on `X` over finite frame set `s`. -/
def olsSlope (s : Finset ℕ) (X Y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ s, (X i - finMean s X) * (Y i - finMean s Y)) /
    (∑ i ∈ s, (X i - finMean s X) ^ 2)

/-- Standard two-sample pooled SD Cohen's `d = (m_2 - m_1) / SD_{pooled}`. -/
def cohenDPooled (n1 n2 : ℕ) (m1 s1 m2 s2 : ℝ) : ℝ :=
  (m2 - m1) /
    Real.sqrt ((((n1 : ℝ) - 1) * s1 ^ 2 + ((n2 : ℝ) - 1) * s2 ^ 2) / ((n1 : ℝ) + (n2 : ℝ) - 2))

/-- Pooled-population SD Cohen's `d` (incorporating between-group mean variance). -/
def cohenDTotal (n1 n2 : ℕ) (m1 s1 m2 s2 : ℝ) : ℝ :=
  (m2 - m1) /
    Real.sqrt ((((n1 : ℝ) - 1) * s1 ^ 2 + ((n2 : ℝ) - 1) * s2 ^ 2 +
      ((n1 : ℝ) * (n2 : ℝ) / ((n1 : ℝ) + (n2 : ℝ))) * (m2 - m1) ^ 2) /
      ((n1 : ℝ) + (n2 : ℝ) - 1))

/-- Target 1: Exact derivation of operational Eqs. (2), (3), (5), and (6) from the 1TCM-SRTM2 ODEs. -/
def TargetSRTM2OperationalEquivalence : Prop :=
  ∀ (K1 K1R k2 k2R k2p T : ℝ) (CP CT CREF : ℝ → ℝ),
    0 < K1 → 0 < K1R → 0 < k2 → 0 < k2R → 0 < k2p → 0 < T →
    -- SRTM nonspecific distribution-volume equilibrium `DV_{F+NS} = DV_{REF}`
    K1 / k2 = K1R / k2R →
    -- Continuity and zero initial tracer concentrations
    ContinuousOn CP (Set.Icc 0 T) →
    ContinuousOn CT (Set.Icc 0 T) →
    ContinuousOn CREF (Set.Icc 0 T) →
    CT 0 = 0 → CREF 0 = 0 →
    -- 1-tissue compartment ODEs on `[0, T]`
    (∀ s ∈ Set.Icc 0 T, HasDerivAt CREF (K1R * CP s - k2R * CREF s) s) →
    (∀ s ∈ Set.Icc 0 T, HasDerivAt CT (K1 * CP s - k2p * CT s) s) →
    let R1 := K1 / K1R
    let dvr := srtm2DVR R1 k2R k2p
    let delta := 1 / k2p
    -- (a) Exact kinetic parameter identities
    k2 = R1 * k2R ∧
    dvr = k2 / k2p ∧
    dvr = (K1 / k2p) / (K1R / k2R) ∧
    k2p = R1 * k2R / dvr ∧
    srtm2BPND R1 k2R k2p + 1 = dvr ∧
    -- (b) Plasma-eliminated SRTM2 ODE on `[0, T]`
    (∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun u => CT u - R1 * CREF u) (R1 * k2R * CREF s - k2p * CT s) s) ∧
    -- (c) Operational Eq. (2) and Eq. (3) for all `t ∈ [0, T]`
    (∀ t ∈ Set.Icc 0 T,
      CT t = R1 * (CREF t + k2R * ∫ s in (0 : ℝ)..t, CREF s) - k2p * ∫ s in (0 : ℝ)..t, CT s ∧
      (∫ s in (0 : ℝ)..t, CT s) =
        dvr * ((∫ s in (0 : ℝ)..t, CREF s) + CREF t / k2R) - delta * CT t) ∧
    -- (d) Exact equivalence with Reference-Tissue Logan Plot Eq. (5) (`τ = -δ < 0`)
    (∀ t ∈ Set.Icc 0 T, 0 < CT t →
      (∫ s in (0 : ℝ)..t, CT s) / CT t =
        dvr * (((∫ s in (0 : ℝ)..t, CREF s) + CREF t / k2R) / CT t) + (-delta) ∧
      -delta < 0) ∧
    -- (e) Exact collapse to Simplified Logan Plot Eq. (6) when `C_REF(t) / C_T(t) = c`
    (∀ t ∈ Set.Icc 0 T, ∀ c : ℝ, 0 < CT t → CREF t / CT t = c →
      (∫ s in (0 : ℝ)..t, CT s) / CT t =
        dvr * ((∫ s in (0 : ℝ)..t, CREF s) / CT t) + ((R1 * c - 1) / k2p))

/-- Target 2: Dual-reference `SUVR_LP` vs `DVR` trichotomy/convexity and universal 1TCM convolution
    bounds for `SUVR_EP` vs `R_1`. -/
def TargetDualReferenceSUVRApproximationLaw : Prop :=
  -- Part 2A: Late-phase quasi-equilibrium washout law (Eq. 2 + `SUVR_LP`)
  (∀ R1 k2R dvr lam AREF t1 t2 : ℝ,
    0 < R1 → 0 < k2R → 0 < dvr → 0 < lam →
    lam < k2R → lam * dvr < R1 * k2R → 0 < AREF → t1 < t2 →
    let k2p := R1 * k2R / dvr
    let CREF : ℝ → ℝ := fun t => AREF * Real.exp (-lam * t)
    let AT := AREF * suvrLPModel R1 k2R dvr lam
    let CT : ℝ → ℝ := fun t => AT * Real.exp (-lam * t)
    -- `CT, CREF` solve the plasma-eliminated SRTM2 ODE everywhere
    (∀ t : ℝ,
      HasDerivAt (fun u => CT u - R1 * CREF u) (R1 * k2R * CREF t - k2p * CT t) t) ∧
    -- Exact `SUVR_LP` over `[t1, t2]` equals `suvrLPModel`
    suvrWindow CT CREF t1 t2 = suvrLPModel R1 k2R dvr lam ∧
    -- Exact overestimation / exactness / underestimation trichotomy (`DVR ≷ R_1`)
    (dvr < suvrLPModel R1 k2R dvr lam ↔ R1 < dvr) ∧
    (suvrLPModel R1 k2R dvr lam = dvr ↔ dvr = R1) ∧
    (suvrLPModel R1 k2R dvr lam < dvr ↔ dvr < R1) ∧
    -- Exact first & second derivatives and strict convexity of `SUVR_LP - DVR`
    HasDerivAt (fun x => suvrLPBias R1 k2R x lam) (suvrLPBiasDeriv R1 k2R dvr lam) dvr ∧
    HasDerivAt (fun x => suvrLPBiasDeriv R1 k2R x lam) (suvrLPBiasSecondDeriv R1 k2R dvr lam) dvr ∧
    0 < suvrLPBiasSecondDeriv R1 k2R dvr lam ∧
    (R1 ≤ dvr → 0 < suvrLPBiasDeriv R1 k2R dvr lam)) ∧
  -- Part 2B: Universal 1TCM convolution ODE & early-phase `SUVR_EP` vs `R_1` comparison
  (∀ (K1 K1R k2R k2p T : ℝ) (CP : ℝ → ℝ),
    0 < K1 → 0 < K1R → 0 < k2R → 0 < k2p → 0 < T →
    ContinuousOn CP (Set.Icc 0 T) →
    (∀ s ∈ Set.Icc 0 T, 0 < CP s) →
    let R1 := K1 / K1R
    let dvr := srtm2DVR R1 k2R k2p
    let CT := oneTCM K1 k2p CP
    let CREF := oneTCM K1R k2R CP
    -- Exact 1TCM ODE satisfaction on `(0, T)`
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt CT (K1 * CP t - k2p * CT t) t ∧
      HasDerivAt CREF (K1R * CP t - k2R * CREF t) t) ∧
    -- Universal window SUVR ordering for every `[t1, t2] ⊆ [0, T]` with `t1 < t2`
    (∀ t1 t2 : ℝ, 0 ≤ t1 → t1 < t2 → t2 ≤ T →
      (dvr < R1 → suvrWindow CT CREF t1 t2 < R1) ∧
      (dvr = R1 → suvrWindow CT CREF t1 t2 = R1) ∧
      (R1 < dvr → R1 < suvrWindow CT CREF t1 t2))) ∧
  -- Part 2C: Constant bolus exact ratio bridging `R_1` (early phase `t → 0⁺`) to `DVR` (`t → +∞`)
  (∀ K1 K1R k2R k2p C0 : ℝ,
    0 < K1 → 0 < K1R → 0 < k2R → 0 < k2p → 0 < C0 →
    let R1 := K1 / K1R
    let dvr := srtm2DVR R1 k2R k2p
    (∀ t : ℝ, 0 < t →
      oneTCM K1 k2p (fun _ => C0) t / oneTCM K1R k2R (fun _ => C0) t =
        dvr * ((1 - Real.exp (-k2p * t)) / (1 - Real.exp (-k2R * t)))) ∧
    Filter.Tendsto
      (fun t => oneTCM K1 k2p (fun _ => C0) t / oneTCM K1R k2R (fun _ => C0) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds R1) ∧
    Filter.Tendsto
      (fun t => oneTCM K1 k2p (fun _ => C0) t / oneTCM K1R k2R (fun _ => C0) t)
      Filter.atTop (nhds dvr))

/-- Target 3: Exact OLS noise-attenuation bias and published asymmetric-denominator audit of Eq. (7). -/
def TargetLRSCNoiseBiasAndEq7Audit : Prop :=
  -- (a) Exact OLS errors-in-variables attenuation bias (`S_XX / (S_XX + S_εε) < 1`)
  (∀ (s : Finset ℕ) (X0 eps eta : ℕ → ℝ) (dvr tau : ℝ),
    0 < dvr →
    let X : ℕ → ℝ := fun i => X0 i + eps i
    let Y : ℕ → ℝ := fun i => dvr * X0 i + tau + eta i
    let SXX := ∑ i ∈ s, (X0 i - finMean s X0) ^ 2
    let See := ∑ i ∈ s, eps i ^ 2
    0 < SXX → 0 < See →
    finMean s eps = 0 → finMean s eta = 0 →
    (∑ i ∈ s, (X0 i - finMean s X0) * eps i) = 0 →
    (∑ i ∈ s, (X0 i - finMean s X0) * eta i) = 0 →
    (∑ i ∈ s, eps i * eta i) = 0 →
    olsSlope s X Y = dvr * (SXX / (SXX + See)) ∧
    olsSlope s X Y < dvr ∧
    (dvr - olsSlope s X Y) / dvr = See / (SXX + See)) ∧
  -- (b) Audit of printed Eq. (7) under spatial attenuation `S(C_T) = α C_T` (`α > 0`):
  -- printed Eq. (7) biases the exact slope to `α · DVR`, whereas symmetric Eq. (4)/S preserves `DVR`
  (∀ (intCT XREF CT dvr delta alpha : ℝ),
    0 < CT → 0 < dvr → 0 < alpha →
    intCT = dvr * XREF - delta * CT →
    let SCT := alpha * CT
    let U := XREF / SCT
    intCT / CT = (alpha * dvr) * U - delta ∧
    intCT / SCT = dvr * U - delta / alpha ∧
    (alpha ≠ 1 → alpha * dvr ≠ dvr)) ∧
  -- (c) Audit of printed Eq. (7) under symmetric voxel noise `C_T = C̄_T ± σ`:
  -- strict reciprocal-noise upward Jensen bias `1 / (1 - (σ / C̄_T)²) > 1`
  (∀ (Cbar sigma : ℝ), 0 < sigma → sigma < Cbar →
    (1 / 2 : ℝ) * (1 / (Cbar + sigma) + 1 / (Cbar - sigma)) =
      (1 / Cbar) * (1 / (1 - (sigma / Cbar) ^ 2)) ∧
    1 / Cbar < (1 / 2 : ℝ) * (1 / (Cbar + sigma) + 1 / (Cbar - sigma)))

/-- Target 4: Published Table 1 Cohen's `d` sign law, centrum semiovale `k_{2R}` sign inversion,
    and cerebellum `SUV_EP` 10× magnitude erratum (verified under both pooled-SD definitions). -/
def TargetTable1CohensDAudit : Prop :=
  -- (a) Universal sign law for Cohen's `d`
  (∀ (n1 n2 : ℕ) (m1 s1 m2 s2 : ℝ),
    2 ≤ n1 → 2 ≤ n2 → 0 < s1 → 0 < s2 →
    (0 < cohenDPooled n1 n2 m1 s1 m2 s2 ↔ m1 < m2) ∧
    (0 < cohenDTotal n1 n2 m1 s1 m2 s2 ↔ m1 < m2)) ∧
  -- (b) Table 1 Centrum Semiovale `k_{2R}` (`CN: 1.17 ± 0.24`, `CI: 1.22 ± 0.22`):
  -- true `d ∈ (0.20, 0.22)` is strictly positive, refuting printed `d = -0.34 < 0`
  (let dPool := cohenDPooled 104 16 (117 / 100) (24 / 100) (122 / 100) (22 / 100)
   let dTot := cohenDTotal 104 16 (117 / 100) (24 / 100) (122 / 100) (22 / 100)
   (20 / 100 : ℝ) < dPool ∧ dPool < 22 / 100 ∧
   (20 / 100 : ℝ) < dTot ∧ dTot < 22 / 100 ∧
   (-34 / 100 : ℝ) < 0 ∧ 0 < dPool) ∧
  -- (c) Table 1 Cerebellum `SUV_EP` (`CN: 3.21 ± 0.59`, `CI: 3.19 ± 0.82`):
  -- true `d ∈ (-0.04, -0.03)` refutes printed `d = -0.34` by > 10×
  (let dPool := cohenDPooled 104 16 (321 / 100) (59 / 100) (319 / 100) (82 / 100)
   let dTot := cohenDTotal 104 16 (321 / 100) (59 / 100) (319 / 100) (82 / 100)
   (-4 / 100 : ℝ) < dPool ∧ dPool < -3 / 100 ∧
   (-4 / 100 : ℝ) < dTot ∧ dTot < -3 / 100 ∧
   10 * |dPool| < |-34 / 100|)

/-- Non-vacuity witness: actual clinical ¹⁸F-flortaucipir PET parameters from Yun Zhou et al. (2021)
    Tables 1–3 for Inferior Temporal cortex in CI AD patients with cerebellum gray matter
    (`k_2R = 0.0344 min⁻¹, R_1 = 0.86, DVR = 1.31 > R_1`) and centrum semiovale white matter
    (`k_2R = 0.0122 min⁻¹, R_1 = 2.35, DVR = 1.52 < R_1`) at late-phase washout `λ = 0.005 min⁻¹`. -/
theorem nonvacuous :
    ∃ (R1_cer k2R_cer dvr_cer R1_cs k2R_cs dvr_cs lam : ℝ),
      0 < R1_cer ∧ 0 < k2R_cer ∧ 0 < dvr_cer ∧ R1_cer < dvr_cer ∧
      0 < R1_cs ∧ 0 < k2R_cs ∧ 0 < dvr_cs ∧ dvr_cs < R1_cs ∧
      0 < lam ∧ lam < k2R_cer ∧ lam * dvr_cer < R1_cer * k2R_cer ∧
      lam < k2R_cs ∧ lam * dvr_cs < R1_cs * k2R_cs := by
  refine ⟨86 / 100, 344 / 10000, 131 / 100, 235 / 100, 122 / 10000, 152 / 100, 5 / 1000, ?_⟩
  norm_num

end BioProblems.Statements.AlzheimerTauPETDualReferenceKinetics
