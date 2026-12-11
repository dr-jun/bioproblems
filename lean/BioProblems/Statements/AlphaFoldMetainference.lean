import Mathlib

/-!
# AlphaFold-Metainference: Distogram Moments, Gaussian Likelihood Convexity, and Variance-Pooling Erratum

Source: Brotzakis ZF, Zhang S, Murtada MH, Vendruscolo M (2025),
*AlphaFold prediction of structural ensembles of disordered proteins*,
Nature Communications 16:1632 (`PMC11829000`, DOI `10.1038/s41467-025-56572-9`).

We formalize the core mathematical equations from Methods
(sections: *AlphaFold-predicted distances*, *Metainference*, *Comparison of SAXS distributions*,
Eqs. (1)–(7)):

1. **64-Bin Distogram Mean & Variance Bounds** (Methods Eqs. (1)–(2)):
   AlphaFold outputs 64 equal-width distance bins spanning `dMin = 2.15625 Å = 69/32 Å` to
   `dMax = 21.84375 Å = 699/32 Å` with step `binWidth = 0.3125 Å = 5/16 Å`.
   We prove that for every probability vector `p` on `Fin 64`, the predicted mean distance
   `d_hat_ij` lies in `[dMin, dMax]`, the variance obeys the exact Koenig–Huygens identity,
   the sharp Bhatia–Davis bound `σ_ij^2 ≤ (dMax - d_hat_ij)(d_hat_ij - dMin)`, and the sharp
   Popoviciu bound `σ_ij^2 ≤ (dMax - dMin)^2 / 4 = 99225 / 1024 Å^2` (`σ_ij ≤ 315 / 32 = 9.84375 Å`),
   attained by the two-point boundary distogram.

2. **Gaussian Metainference Likelihood, Energy Convexity & SAXS KL Divergence**
   (Methods Eqs. (3)–(5), (7)):
   We prove positivity and peak optimality of the Gaussian likelihood (Eq. (4)), the exact
   `-k_B T log p` bridge from Eq. (4) to Eq. (5), non-negativity, exact zero characterization,
   strict convexity (with exact Jensen defect) and harmonic restoring-force derivatives of the
   restraint energy in the residual `d_ij^AF - d_ij(X)`, multi-replica non-negativity, and
   Gibbs' inequality (`D_KL(P ‖ Q) ≥ 0`, with equality iff `P = Q`) for the SAXS validation
   metric (Eq. (7)).

3. **Mathematical Erratum in Eq. (6) & Exact Variance-Pooling Tradeoff**
   (Methods Eqs. (5)–(6)):
   Printed Eq. (6) writes
   `E_σ = k_B T ∑_{r,i} [-log(σ_{r,i}^B) + (1/2) log((σ_{r,i}^B)^2 + (σ_i^SEM)^2)]`.
   We prove this printed formula contains a **genuine sign erratum**: its single-term derivative
   with respect to `σ_B > 0` is strictly negative for EVERY `r ∈ ℝ`, `σ_B > 0`, `σ_SEM > 0`, so
   the total energy is strictly decreasing in `σ_B` on `(0, ∞)` with NO finite minimizer
   (explicit counterexample inside the paper's Gibbs sampling box `[0.0001, 10]`: at `r = 2`,
   `σ_SEM = 1`, energy drops strictly from `> 1` at `σ_B = 1` to `< 1/10` at `σ_B = 10`, driving
   Gibbs sampling to the upper boundary and corresponding to an improper linear prior
   `p(σ_B) ∝ σ_B` rather than the Jeffreys prior `p(σ_B) ∝ 1/σ_B`).
   We formalize BOTH corrected formulations:
   - the sign-corrected scale-Jeffreys energy (`+log σ_B + (1/2) log(σ_B^2 + σ_SEM^2)`), which
     restores a positive penalty for large `σ_B` (`2 σ_B^2 ≥ r^2`) and has unique global optimum
     `σ_B = |r| / √2` at `σ_SEM = 0`, and
   - the unified pooled-variance energy `r^2 / (2(σ_B^2 + σ_SEM^2)) + c log(σ_B^2 + σ_SEM^2)`
     (`c = 1/2` for Eq. (4) Gaussian NLL; `c = 1` for PLUMED `MGAUSS` / Bonomi 2016 Jeffreys
     prior on pooled uncertainty `√(σ_B^2 + σ_SEM^2)`), proving the exact two-regime
     variance-pooling tradeoff: unique interior optimum `(σ_B*)^2 = r^2 / (2 c) - σ_SEM^2` when
     `r^2 > 2 c σ_SEM^2`, and unique boundary collapse `σ_B* = 0` when `r^2 ≤ 2 c σ_SEM^2`.
-/

namespace BioProblems.Statements.AlphaFoldMetainference

/-- Lower bin center `d_1 = 2.15625 Å = 69/32 Å` of the 64-bin AlphaFold distogram (Methods). -/
noncomputable def dMin : ℝ := 69 / 32

/-- Upper bin center `d_64 = 21.84375 Å = 699/32 Å` of the 64-bin AlphaFold distogram (Methods). -/
noncomputable def dMax : ℝ := 699 / 32

/-- Uniform bin width `Δd = 0.3125 Å = 5/16 Å` across the 64 AlphaFold distogram bins (Methods). -/
noncomputable def binWidth : ℝ := 5 / 16

/-- Center value `d^b` of AlphaFold distogram bin `b ∈ {0, …, 63}` (Methods Eqs. (1)–(2)). -/
noncomputable def afBinCenter (b : Fin 64) : ℝ :=
  dMin + (b : ℕ) * binWidth

/-- Predicate expressing that `p : Fin 64 → ℝ` is a valid probability vector on the 64 bins. -/
def IsDistogramProb (p : Fin 64 → ℝ) : Prop :=
  (∀ b : Fin 64, 0 ≤ p b) ∧ (∑ b : Fin 64, p b = 1)

/-- AlphaFold-predicted mean inter-residue distance `d_hat_ij` (Methods Eq. (1)). -/
noncomputable def distogramMean (p : Fin 64 → ℝ) : ℝ :=
  ∑ b : Fin 64, afBinCenter b * p b

/-- Variance `σ_ij^2` of the 64-bin AlphaFold distogram distribution (Methods Eq. (2) squared). -/
noncomputable def distogramVar (p : Fin 64 → ℝ) : ℝ :=
  ∑ b : Fin 64, (afBinCenter b - distogramMean p) ^ 2 * p b

/-- Standard deviation `σ_ij` of the 64-bin AlphaFold distogram distribution (Methods Eq. (2)). -/
noncomputable def distogramStd (p : Fin 64 → ℝ) : ℝ :=
  Real.sqrt (distogramVar p)

/-- Gaussian Metainference likelihood `p(d^AF | X, σ_SEM, σ_B)` as a function of the residual
`res = d_ij^AF - d_ij(X)` and error parameters `sB = σ_{r,i}^B`, `sSEM = σ_i^SEM`
(Methods Eq. (4)). -/
noncomputable def gaussianLikelihood (res sB sSEM : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * Real.sqrt (sB ^ 2 + sSEM ^ 2))) *
    Real.exp (-(1 / 2) * (res ^ 2 / (sB ^ 2 + sSEM ^ 2)))

/-- Single-term quadratic data-restraint energy `(k_B T / 2) * res^2 / (σ_B^2 + σ_SEM^2)`
(Methods Eq. (5)). -/
noncomputable def dataRestraintEnergy (kBT res sB sSEM : ℝ) : ℝ :=
  (kBT / 2) * (res ^ 2 / (sB ^ 2 + sSEM ^ 2))

/-- Negative log-likelihood energy `-k_B T log p(d^AF | X, σ_SEM, σ_B)` linking Eq. (4) to Eq. (5). -/
noncomputable def metainferenceNegLogLikelihood (kBT res sB sSEM : ℝ) : ℝ :=
  -kBT * Real.log (gaussianLikelihood res sB sSEM)

/-- Multi-replica quadratic data-restraint sum in the Metainference energy function `E_MI`
(Methods Eq. (5), sum over `N_R` replicas and `N_D` distance data points). -/
noncomputable def totalRestraintEnergy {NR ND : ℕ} (kBT : ℝ)
    (res sB : Fin NR → Fin ND → ℝ) (sSEM : Fin ND → ℝ) : ℝ :=
  (kBT / 2) * ∑ r : Fin NR, ∑ i : Fin ND, (res r i) ^ 2 / ((sB r i) ^ 2 + (sSEM i) ^ 2)

/-- Kullback–Leibler divergence `D_KL(P ‖ Q)` between SAXS-derived and simulated pairwise distance
distributions (Methods Eq. (7)). -/
noncomputable def klDivergence {N : ℕ} (P Q : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, P i * Real.log (P i / Q i)

/-- Single-term dimensionless Metainference data+error energy `(E_MI - E_MD) / (k_B T)` using the
**printed** Eq. (6) error term `-log(σ_B) + (1/2) log(σ_B^2 + σ_SEM^2)` (Methods Eqs. (5)–(6)). -/
noncomputable def printedErrorEnergy (r sB sSEM : ℝ) : ℝ :=
  r ^ 2 / (2 * (sB ^ 2 + sSEM ^ 2)) - Real.log sB + (1 / 2) * Real.log (sB ^ 2 + sSEM ^ 2)

/-- Single-term dimensionless Metainference data+error energy with the **sign-corrected**
scale-Jeffreys prior term `+log(σ_B) + (1/2) log(σ_B^2 + σ_SEM^2)` arising from
`p(σ_B) ∝ 1 / σ_B` under `E = -k_B T log p_MI` (corrected Methods Eq. (6)). -/
noncomputable def scaleJeffreysErrorEnergy (r sB sSEM : ℝ) : ℝ :=
  r ^ 2 / (2 * (sB ^ 2 + sSEM ^ 2)) + Real.log sB + (1 / 2) * Real.log (sB ^ 2 + sSEM ^ 2)

/-- Unified pooled-variance dimensionless Metainference energy
`r^2 / (2 (σ_B^2 + σ_SEM^2)) + c log(σ_B^2 + σ_SEM^2)`:
`c = 1/2` recovers the exact Gaussian negative log-likelihood from Eq. (4) (up to `(1/2) log(2π)`),
and `c = 1` recovers PLUMED `MGAUSS` / Bonomi (2016) Metainference with Jeffreys prior on the
pooled uncertainty `√(σ_B^2 + σ_SEM^2)` (up to `(1/2) log π`). -/
noncomputable def pooledErrorEnergy (c r sB sSEM : ℝ) : ℝ :=
  r ^ 2 / (2 * (sB ^ 2 + sSEM ^ 2)) + c * Real.log (sB ^ 2 + sSEM ^ 2)

/-- Target 1: 64-bin AlphaFold distogram geometry, mean range `[dMin, dMax]`, Koenig–Huygens
variance identity, non-negativity & zero-variance characterization, sharp Bhatia–Davis and
Popoviciu variance/standard-deviation bounds, and attainment witness (Methods Eqs. (1)–(2)). -/
def TargetDistogramMomentsAndPopoviciu : Prop :=
  (afBinCenter ⟨0, by decide⟩ = dMin ∧
   afBinCenter ⟨63, by decide⟩ = dMax ∧
   ∀ b : Fin 64, dMin ≤ afBinCenter b ∧ afBinCenter b ≤ dMax) ∧
  (∀ (p : Fin 64 → ℝ), IsDistogramProb p →
    dMin ≤ distogramMean p ∧
    distogramMean p ≤ dMax ∧
    distogramVar p = (∑ b : Fin 64, (afBinCenter b) ^ 2 * p b) - (distogramMean p) ^ 2 ∧
    0 ≤ distogramVar p ∧
    (distogramVar p = 0 ↔ ∀ b : Fin 64, p b = 0 ∨ afBinCenter b = distogramMean p) ∧
    distogramVar p ≤ (dMax - distogramMean p) * (distogramMean p - dMin) ∧
    distogramVar p ≤ (dMax - dMin) ^ 2 / 4 ∧
    distogramStd p ≤ (dMax - dMin) / 2) ∧
  (∃ (p : Fin 64 → ℝ), IsDistogramProb p ∧
    distogramMean p = 12 ∧
    distogramVar p = (dMax - dMin) ^ 2 / 4 ∧
    distogramStd p = (dMax - dMin) / 2)

/-- Target 2: Gaussian Metainference likelihood positivity, peak optimality and exact
`-k_B T log p` energy bridge (Eq. (4) → Eq. (5)); restraint energy non-negativity, exact
strict-convexity Jensen identity, harmonic force & stiffness derivatives, multi-replica
non-negativity (Eq. (5)); and SAXS KL-divergence Gibbs inequality (Eq. (7)). -/
def TargetMetainferenceLikelihoodEnergyAndKL : Prop :=
  (∀ (kBT res sB sSEM : ℝ), 0 < kBT → 0 < sB ^ 2 + sSEM ^ 2 →
    0 < gaussianLikelihood res sB sSEM ∧
    gaussianLikelihood res sB sSEM ≤ gaussianLikelihood 0 sB sSEM ∧
    (gaussianLikelihood res sB sSEM = gaussianLikelihood 0 sB sSEM ↔ res = 0) ∧
    metainferenceNegLogLikelihood kBT res sB sSEM =
      dataRestraintEnergy kBT res sB sSEM +
        (kBT / 2) * Real.log (2 * Real.pi * (sB ^ 2 + sSEM ^ 2))) ∧
  (∀ (kBT sB sSEM : ℝ), 0 < kBT → 0 < sB ^ 2 + sSEM ^ 2 →
    (∀ (res : ℝ), 0 ≤ dataRestraintEnergy kBT res sB sSEM ∧
      (dataRestraintEnergy kBT res sB sSEM = 0 ↔ res = 0)) ∧
    (∀ (r1 r2 t : ℝ),
      dataRestraintEnergy kBT (t * r1 + (1 - t) * r2) sB sSEM =
        t * dataRestraintEnergy kBT r1 sB sSEM +
        (1 - t) * dataRestraintEnergy kBT r2 sB sSEM -
        (kBT / (2 * (sB ^ 2 + sSEM ^ 2))) * t * (1 - t) * (r1 - r2) ^ 2) ∧
    (∀ (r1 r2 t : ℝ), 0 < t → t < 1 → r1 ≠ r2 →
      dataRestraintEnergy kBT (t * r1 + (1 - t) * r2) sB sSEM <
        t * dataRestraintEnergy kBT r1 sB sSEM +
        (1 - t) * dataRestraintEnergy kBT r2 sB sSEM) ∧
    (∀ (res : ℝ),
      HasDerivAt (fun r => dataRestraintEnergy kBT r sB sSEM)
        (kBT * res / (sB ^ 2 + sSEM ^ 2)) res ∧
      HasDerivAt (fun r => kBT * r / (sB ^ 2 + sSEM ^ 2))
        (kBT / (sB ^ 2 + sSEM ^ 2)) res)) ∧
  (∀ (NR ND : ℕ) (kBT : ℝ) (res sB : Fin NR → Fin ND → ℝ) (sSEM : Fin ND → ℝ),
    0 < kBT → (∀ r i, 0 < (sB r i) ^ 2 + (sSEM i) ^ 2) →
    0 ≤ totalRestraintEnergy kBT res sB sSEM ∧
    (totalRestraintEnergy kBT res sB sSEM = 0 ↔ ∀ r i, res r i = 0)) ∧
  (∀ (N : ℕ) (P Q : Fin N → ℝ),
    (∀ i, 0 < P i) → (∀ i, 0 < Q i) → (∑ i, P i = 1) → (∑ i, Q i = 1) →
    0 ≤ klDivergence P Q ∧ (klDivergence P Q = 0 ↔ ∀ i, P i = Q i))

/-- Target 3: Erratum proof and concrete counterexample for printed Eq. (6), restoring penalty of
the sign-corrected scale-Jeffreys energy, and exact two-regime variance-pooling tradeoff between
`σ_B^2` and `σ_SEM^2` for Eq. (4) Gaussian NLL (`c = 1/2`) and PLUMED `MGAUSS` (`c = 1`). -/
def TargetVariancePoolingAndEq6Erratum : Prop :=
  -- (1) Genuine sign erratum in printed Eq. (6): strictly negative derivative and global strict
  -- decrease on (0, ∞), hence no finite minimizer, plus explicit counterexample in [0.0001, 10]
  (∀ (r sB sSEM : ℝ), 0 < sB → 0 < sSEM →
    HasDerivAt (fun s => printedErrorEnergy r s sSEM)
      (-(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 - sSEM ^ 2 / (sB * (sB ^ 2 + sSEM ^ 2))) sB ∧
    -(r ^ 2 * sB) / (sB ^ 2 + sSEM ^ 2) ^ 2 - sSEM ^ 2 / (sB * (sB ^ 2 + sSEM ^ 2)) < 0) ∧
  (∀ (r sSEM s1 s2 : ℝ), 0 < sSEM → 0 < s1 → s1 < s2 →
    printedErrorEnergy r s2 sSEM < printedErrorEnergy r s1 sSEM) ∧
  (printedErrorEnergy 2 10 1 < 1 / 10 ∧ 1 < printedErrorEnergy 2 1 1) ∧
  -- (2) Sign-corrected Eq. (6) (+log σ_B from Jeffreys prior p(σ_B) ∝ 1/σ_B)
  (∀ (r sB sSEM : ℝ), 0 < sB → 0 < sSEM →
    HasDerivAt (fun s => scaleJeffreysErrorEnergy r s sSEM)
      ((2 * sB ^ 4 + (3 * sSEM ^ 2 - r ^ 2) * sB ^ 2 + sSEM ^ 4) /
        (sB * (sB ^ 2 + sSEM ^ 2) ^ 2)) sB ∧
    (r ^ 2 ≤ 2 * sB ^ 2 →
      0 < (2 * sB ^ 4 + (3 * sSEM ^ 2 - r ^ 2) * sB ^ 2 + sSEM ^ 4) /
        (sB * (sB ^ 2 + sSEM ^ 2) ^ 2))) ∧
  (∀ (r sB : ℝ), r ≠ 0 → 0 < sB →
    scaleJeffreysErrorEnergy r (|r| / Real.sqrt 2) 0 ≤ scaleJeffreysErrorEnergy r sB 0 ∧
    (scaleJeffreysErrorEnergy r (|r| / Real.sqrt 2) 0 = scaleJeffreysErrorEnergy r sB 0 ↔
      sB = |r| / Real.sqrt 2)) ∧
  -- (3) Exact two-regime variance-pooling tradeoff for pooledErrorEnergy (c = 1/2 & c = 1)
  (∀ (c r sSEM : ℝ), 0 < c → 0 < sSEM →
    (∀ (sB : ℝ),
      HasDerivAt (fun s => pooledErrorEnergy c r s sSEM)
        (sB * (2 * c * (sB ^ 2 + sSEM ^ 2) - r ^ 2) / (sB ^ 2 + sSEM ^ 2) ^ 2) sB) ∧
    (2 * c * sSEM ^ 2 < r ^ 2 →
      let sStar := Real.sqrt (r ^ 2 / (2 * c) - sSEM ^ 2)
      0 < sStar ∧
      sStar ^ 2 + sSEM ^ 2 = r ^ 2 / (2 * c) ∧
      ∀ (sB : ℝ),
        pooledErrorEnergy c r sStar sSEM ≤ pooledErrorEnergy c r sB sSEM ∧
        (pooledErrorEnergy c r sStar sSEM = pooledErrorEnergy c r sB sSEM ↔
          sB ^ 2 = sStar ^ 2)) ∧
    (r ^ 2 ≤ 2 * c * sSEM ^ 2 →
      ∀ (sB : ℝ),
        pooledErrorEnergy c r 0 sSEM ≤ pooledErrorEnergy c r sB sSEM ∧
        (pooledErrorEnergy c r 0 sSEM = pooledErrorEnergy c r sB sSEM ↔ sB = 0)))

/-- Non-vacuity witness using the paper's exact 64-bin distogram endpoints (`2.15625` to
`21.84375 Å`), Popoviciu variance ceiling (`99225 / 1024 Å^2`), and Gibbs sampling domain
`σ_B ∈ [0.0001, 10]` at `r = 2 Å`, `σ_SEM = 1 Å`, `σ_B = 1 Å`. -/
theorem nonvacuous :
    afBinCenter ⟨0, by decide⟩ = 69 / 32 ∧
    afBinCenter ⟨63, by decide⟩ = 699 / 32 ∧
    (dMax - dMin) ^ 2 / 4 = 99225 / 1024 ∧
    dataRestraintEnergy 1 2 1 1 = 1 ∧
    (1 / 10000 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold afBinCenter dMin binWidth; norm_num
  · unfold afBinCenter dMin binWidth; norm_num
  · unfold dMax dMin; norm_num
  · unfold dataRestraintEnergy; norm_num
  · norm_num
  · norm_num

end BioProblems.Statements.AlphaFoldMetainference
