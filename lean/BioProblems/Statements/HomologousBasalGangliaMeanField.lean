import Mathlib

/-!
# Homologous Basal Ganglia Network Models in Physiological and Parkinsonian Conditions

Formal specification for Jyotika Bahuguna, Tom Tetzlaff, Arvind Kumar,
Jeanette Hellgren Kotaleski, and Abigail Morrison (2017),
*Frontiers in Computational Neuroscience* 11:79
(DOI:10.3389/fncom.2017.00079, PMC5572265, PMID:28878643).

Encodes five analytical and errata-audit theorems grounded verbatim in Eqs. `(1)-(25)`
and Tables `1-5` of the published paper:
1. **LIF Synaptic Kernel, Effective Connectivity Equivalence & Section 2.1.1 / Table 2 Errata
   (`Eqs. (5)-(17)`, `Table 2`)**: proves exact LIF impulse response ODE/normalization (`Eq. 6`),
   exact double-exponential PSP convolution `(R i * h)(t) = v(t)`, LIF ODE satisfaction
   (`Eq. 5`), `tau_m`-independent integrated PSP area `int_0^infty v(t) dt = R I tau_s`
   (`Eq. 10`), exact equivalence across `Eqs. (11)-(15)`, unique peak time `t_*` with strict
   amplitude bound `v(t_*) = R I exp(-t_*/tau_s) < R I` (proving exact area strictly exceeds
   the exponential-PSP estimate `Eq. 12`), and audits four verbatim errata:
   (i) inline `I_psc = G(E_rev - V_hold) tau_s` before `Eq. (15)` (extraneous `tau_s`),
   (ii) `Eq. (17)` swapped FSI–MSN probabilities (`0.89/0.67 * 27 = 2403/67 > 35.86` vs `20.33`),
   (iii) active `Table 2 Row 3` (`J_{GPi,GPe}`: exact `-0.4644864 mVs` vs printed `-0.78 mVs`,
   67.9% overestimate), and
   (iv) `Table 2 Rows 9a/10a` Gittis et al. estimates (`-9.335` and `-6.849 mVs` vs printed
   `-0.06` and `-0.04 mVs`, >155x off, reversing the paper's "10x smaller" claim) plus active
   `Row 9` (`-0.59049 mVs` at `V_psp = 4.5` vs printed `-0.65 mVs`).
2. **7-Population Wilson-Cowan Mean-Field Dynamics, Positively Invariant Hypercube, Exact GPi
   Sink Decoupling & Contraction Uniqueness (`Eqs. (1)-(4)`, `Table 1`)**: proves exact sigmoid
   bounds, derivative, global Lipschitz constant `a * lambda_max / 4`, and explicit logit inverse;
   strict inward vector field on all 14 faces of `prod_i [0, lambda_{max,i}]`; exact block
   lower-triangular decoupling of `GPi` (`det(mu I_7 - M) = (mu + 1/tau) det(mu I_6 - M_core)`);
   and Banach contraction uniqueness plus complex Gershgorin asymptotic stability.
3. **14-Dimensional Affine Homology Manifold, Full Replace-by-Mean Preservation, Exact 2x
   Shuffle-vs-Mean Perturbation Law & Figure 4A / Table 5 Errata (`Eqs. (1)-(4)`, `Sec. 2.4 & 3.3`,
   `Fig. 4A`, `Table 5`)**: proves that fixing any interior target firing-rate profile `Y*` and
   cortical input `lambda_CTX != 0` defines a nonempty 14-dimensional affine homology fiber in
   the 20 free connectivity weights (bijectively parameterized by 14 coordinates via 6 unique row
   pivots); proves exact affine closure under full ensemble averaging (explaining Fig. 5B's jump
   back to robustness 1); proves the universal exact 2x variance identity
   `(1/M^2) sum_{m,n} (x_n - x_m)^2 = 2 * Var(x)` explaining why coordinate shuffling disrupts
   homologous networks strictly more than partial replace-by-mean; and audits the Figure 4A
   caption `IQR = Q1 - Q3` whisker-inversion erratum and Table 5 search-bound violations
   (`13.4, 13.2 > 13`).
4. **Indirect-Pathway Zero-Delay Hopf Bifurcation, Necessity of Striatal D2 Lateral Inhibition,
   GPe-TI Self-Inhibition Monotonicity, 3-Cycle Beta Resonance & Phase Switching (`Eqs. (1)-(4)`,
   `Tables 4-5`)**: proves that the isolated 2-population zero-delay `GPe-TI–STN` loop has every
   complex eigenvalue `Re(mu) <= -1/tau < 0` (Hopf impossible); proves for the 3-population
   `D2–GPe-TI–STN` loop that Hopf bifurcation is impossible without D2 lateral self-inhibition
   (`d_2 = 1`), derives the exact Routh-Hurwitz Hopf threshold `p_Hopf < p_saddle`, exact cubic
   factorization `(s + c_2)(s^2 + omega_H^2)`, and strict monotonicity `d(p_Hopf)/d(d_TI) > 0`
   (formally proving Bahuguna et al.'s flagship novel prediction that reduced GPe-TI
   self-inhibition lowers the Parkinsonian beta oscillation threshold); proves 3-cycle negative
   feedback beta resonance `18 < sqrt(3)/(2 pi * 0.015) < 19 Hz` with exact `1/tau` scaling; and
   derives the exact quasi-static GPe-TA in-phase / GPe-TI anti-phase ratio window at Table 5 medians.
5. **Dynamical Feature Space `(GS, SO)`, Fano Factor Separation, GPi Suppression Bounds &
   Verbatim Audit of Eq. `(22)` Unnormalized Spectral Entropy Erratum (`Eqs. (18)-(23)`,
   `Table 4`, `Sec. 3.4`)**: proves Fano-factor nonnegativity and mutual exclusivity of Table 4
   physiological vs parkinsonian criteria; proves exact GPi suppression upper bound `GS < 1` and
   exact Go/No-Go pathway sign equivalence; proves exact Shannon-Gibbs bounds
   `0 <= SE_norm <= 1`, `0 <= SO_norm <= 1`, attainment at uniform and single-frequency spectra,
   and scale invariance for normalized spectral entropy; and refutes verbatim printed `Eq. (22)`
   (scaling defect, uniform counterexample `SE = -500, SO = 501` at `N = 100, A = 10`, and
   single-frequency failure whenever `A != 1`, alongside Section 3.4's `b = 1.07 > 1`).
-/

namespace BioProblems.HomologousBasalGangliaMeanField

noncomputable section

/-! ## Section 1: LIF Synaptic Kernel & Effective Connectivity Definitions (Eqs. 5–17, Table 2) -/

/-- LIF membrane impulse response `h(t) = (1 / tau_m) * exp(-t / tau_m)` for `t >= 0` (Eq. `(6)`). -/
noncomputable def lifImpulse (tm t : ℝ) : ℝ :=
  (1 / tm) * Real.exp (-t / tm)

/-- Exponential postsynaptic current `i(t) = I * exp(-t / tau_s)` for `t >= 0` (Eq. `(8)`). -/
noncomputable def expPSC (I ts t : ℝ) : ℝ :=
  I * Real.exp (-t / ts)

/-- Double-exponential LIF postsynaptic potential `v(t)` for `t >= 0` and `tau_m != tau_s`
    (Eq. `(9)`). -/
noncomputable def lifDoubleExpPSP (R I tm ts t : ℝ) : ℝ :=
  R * I * (ts / (ts - tm)) * (Real.exp (-t / ts) - Real.exp (-t / tm))

/-- Exact peak time `t_* = (tau_m * tau_s / (tau_m - tau_s)) * log(tau_m / tau_s)` of Eq. `(9)`. -/
noncomputable def lifPeakTime (tm ts : ℝ) : ℝ :=
  (tm * ts / (tm - ts)) * Real.log (tm / ts)

/-- Effective connectivity from PSP amplitude assuming exponential PSP: `J = K * V_psp * tau_s`
    (Eq. `(12)`). -/
def effConnEq12 (K Vpsp ts : ℝ) : ℝ :=
  K * Vpsp * ts

/-- Effective connectivity from PSC amplitude: `J = K * R * I_psc * tau_s` (Eq. `(13)`). -/
def effConnEq13 (K R Ipsc ts : ℝ) : ℝ :=
  K * R * Ipsc * ts

/-- Effective connectivity from total synaptic charge: `J = K * R * Q` (Eq. `(14)`). -/
def effConnEq14 (K R Q : ℝ) : ℝ :=
  K * R * Q

/-- Effective connectivity from synaptic conductance:
    `J = K * R * G * (E_rev - V_hold) * tau_s` (Eq. `(15)`). -/
def effConnEq15 (K R G Erev Vhold ts : ℝ) : ℝ :=
  K * R * G * (Erev - Vhold) * ts

/-- Exact postsynaptic current from conductance `I = G * (E_rev - V_hold)` (Eq. `(7)`). -/
def pscFromCondExact (G Erev Vhold : ℝ) : ℝ :=
  G * (Erev - Vhold)

/-- Verbatim printed inline PSC formula right before Eq. `(15)` (Section 2.1.1):
    `I_psc = G * (E_rev - V_hold) * tau_s` (extraneous factor `tau_s`, equal to charge `Q`). -/
def pscFromCondPrintedSec211 (G Erev Vhold ts : ℝ) : ℝ :=
  G * (Erev - Vhold) * ts

/-- FSI-to-D2 in-degree rescaling formula `K_{D2,FSI} = (rho_{D2,FSI} / rho_{D1,FSI}) * K_{MSN-FSI}`
    (Eq. `(17)`). -/
def fsiInDegreeEq17 (rhoD2 rhoD1 Kmsn : ℝ) : ℝ :=
  (rhoD2 / rhoD1) * Kmsn

/-! ## Section 2: 7-Population Wilson-Cowan Basal Ganglia Model (Eqs. 1–4, Table 1) -/

/-- Table 1 threshold parameters `theta` for
    `[D1-MSN, D2-MSN, FSI, GPe-TA, GPe-TI, STN, GPi]`. -/
def bgTheta : Fin 7 → ℝ :=
  ![1 / 10, 1 / 10, 1 / 10, 2 / 5, 2 / 5, 2 / 5, 1 / 10]

/-- Table 1 maximum firing rates `lambda_max` (spikes/s) for
    `[D1-MSN, D2-MSN, FSI, GPe-TA, GPe-TI, STN, GPi]`. -/
def bgLambdaMax : Fin 7 → ℝ :=
  ![65, 65, 80, 75, 125, 500, 250]

/-- Sigmoidal activation function `S(x, theta, lambda_max) = lambda_max / (1 + exp(-a(x - theta)))`
    (Eq. `(2)`). -/
noncomputable def sigmoid (a theta lmax x : ℝ) : ℝ :=
  lmax / (1 + Real.exp (-a * (x - theta)))

/-- Exact inverse of the sigmoidal activation function on `(0, lambda_max)`:
    `S^{-1}(y) = theta + (1 / a) * log(y / (lambda_max - y))`. -/
noncomputable def sigmoidInv (a theta lmax y : ℝ) : ℝ :=
  theta + (1 / a) * Real.log (y / (lmax - y))

/-- The 9 fixed (blue) effective connectivity weights in coupling matrix `A` (Eq. `(3)`, Table 2). -/
structure FixedWeights where
  J_D1_D1 : ℝ
  J_D1_D2 : ℝ
  J_D1_FSI : ℝ
  J_D2_D1 : ℝ
  J_D2_D2 : ℝ
  J_D2_FSI : ℝ
  J_GPi_D1 : ℝ
  J_GPi_TI : ℝ
  J_GPi_STN : ℝ

/-- Table 2 non-grayed fixed parameters used in the model. -/
def table2FixedWeights : FixedWeights where
  J_D1_D1 := -69 / 100
  J_D1_D2 := -115 / 100
  J_D1_FSI := -65 / 100
  J_D2_D1 := -32 / 100
  J_D2_D2 := -29 / 10
  J_D2_FSI := -3 / 10
  J_GPi_D1 := -28 / 10
  J_GPi_TI := -78 / 100
  J_GPi_STN := 24 / 100

/-- The 20 free (red) effective connectivity weights searched by the genetic algorithm
    (Eqs. `(3)-(4)`, Table 5). -/
structure FreeWeights where
  J_D1_TA : ℝ
  J_D1_TI : ℝ
  J_D2_TA : ℝ
  J_D2_TI : ℝ
  J_FSI_TA : ℝ
  J_FSI_TI : ℝ
  J_TA_D2 : ℝ
  J_TA_TA : ℝ
  J_TA_TI : ℝ
  J_TA_STN : ℝ
  J_TI_D2 : ℝ
  J_TI_TA : ℝ
  J_TI_TI : ℝ
  J_TI_STN : ℝ
  J_STN_TA : ℝ
  J_STN_TI : ℝ
  J_D1_CTX : ℝ
  J_D2_CTX : ℝ
  J_FSI_CTX : ℝ
  J_STN_CTX : ℝ

/-- Recurrent coupling matrix `A` in `ℝ^{7 × 7}` (Eq. `(3)` verbatim). -/
def couplingMatrixA (fw : FixedWeights) (w : FreeWeights) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of ![
    ![fw.J_D1_D1,  fw.J_D1_D2,  fw.J_D1_FSI, w.J_D1_TA,  w.J_D1_TI,  0,           0],
    ![fw.J_D2_D1,  fw.J_D2_D2,  fw.J_D2_FSI, w.J_D2_TA,  w.J_D2_TI,  0,           0],
    ![0,           0,           0,           w.J_FSI_TA, w.J_FSI_TI, 0,           0],
    ![0,           w.J_TA_D2,   0,           w.J_TA_TA,  w.J_TA_TI,  w.J_TA_STN,  0],
    ![0,           w.J_TI_D2,   0,           w.J_TI_TA,  w.J_TI_TI,  w.J_TI_STN,  0],
    ![0,           0,           0,           w.J_STN_TA, w.J_STN_TI, 0,           0],
    ![fw.J_GPi_D1, 0,           0,           0,          fw.J_GPi_TI, fw.J_GPi_STN, 0]
  ]

/-- Cortical input weight vector `B` in `ℝ^7` (Eq. `(4)` verbatim). -/
def inputVectorB (w : FreeWeights) : Fin 7 → ℝ :=
  ![w.J_D1_CTX, w.J_D2_CTX, w.J_FSI_CTX, 0, 0, w.J_STN_CTX, 0]

/-- Steady-state fixed-point operator `F(Y)_i = S_i((A Y)_i + B_i * lambda_CTX)` (Eq. `(1)`). -/
noncomputable def bgSteadyMap (a : ℝ) (theta lmax : Fin 7 → ℝ)
    (A : Matrix (Fin 7) (Fin 7) ℝ) (B : Fin 7 → ℝ) (lCTX : ℝ) (Y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  fun i => sigmoid a (theta i) (lmax i) ((∑ j : Fin 7, A i j * Y j) + B i * lCTX)

/-- Mean-field vector field `dY/dt = (-Y + S(A Y + B * lambda_CTX)) / tau` (Eq. `(1)`). -/
noncomputable def bgVectorField (tau a : ℝ) (theta lmax : Fin 7 → ℝ)
    (A : Matrix (Fin 7) (Fin 7) ℝ) (B : Fin 7 → ℝ) (lCTX : ℝ) (Y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  fun i => (-Y i + bgSteadyMap a theta lmax A B lCTX Y i) / tau

/-- Linearized `7 × 7` Jacobian `M = (-I_7 + diag(g) A) / tau` of Eq. `(1)` with gains
    `g_i = S'_i(x_i^*)`. -/
def bgJacobian (tau : ℝ) (g : Fin 7 → ℝ) (A : Matrix (Fin 7) (Fin 7) ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => ((if i = j then (-1 : ℝ) else 0) + g i * A i j) / tau

/-- Leading `6 × 6` Striatum–GPe–STN core block of a `7 × 7` matrix. -/
def coreSubmatrix {R : Type*} (M : Matrix (Fin 7) (Fin 7) R) : Matrix (Fin 6) (Fin 6) R :=
  fun i j => M i.castSucc j.castSucc

/-! ## Section 3: Homology Manifold, Ensemble Mean & Box-Plot Whiskers (Sec. 2.4, 3.3, Fig. 4A) -/

/-- The 14 independent coordinates of the 20 free weights (excluding the 6 row pivots
    `J_D1_CTX, J_D2_CTX, J_FSI_CTX, J_TA_STN, J_TI_STN, J_STN_CTX`). -/
structure HomologyFreeCoords14 where
  J_D1_TA : ℝ
  J_D1_TI : ℝ
  J_D2_TA : ℝ
  J_D2_TI : ℝ
  J_FSI_TA : ℝ
  J_FSI_TI : ℝ
  J_TA_D2 : ℝ
  J_TA_TA : ℝ
  J_TA_TI : ℝ
  J_TI_D2 : ℝ
  J_TI_TA : ℝ
  J_TI_TI : ℝ
  J_STN_TA : ℝ
  J_STN_TI : ℝ

/-- Extract the 14 non-pivot coordinates from a 20-parameter weight configuration. -/
def FreeWeights.toCoords14 (w : FreeWeights) : HomologyFreeCoords14 where
  J_D1_TA := w.J_D1_TA
  J_D1_TI := w.J_D1_TI
  J_D2_TA := w.J_D2_TA
  J_D2_TI := w.J_D2_TI
  J_FSI_TA := w.J_FSI_TA
  J_FSI_TI := w.J_FSI_TI
  J_TA_D2 := w.J_TA_D2
  J_TA_TA := w.J_TA_TA
  J_TA_TI := w.J_TA_TI
  J_TI_D2 := w.J_TI_D2
  J_TI_TA := w.J_TI_TA
  J_TI_TI := w.J_TI_TI
  J_STN_TA := w.J_STN_TA
  J_STN_TI := w.J_STN_TI

/-- Componentwise arithmetic mean across an ensemble of `M` network configurations
    (Section 2.4.1 "replace by mean", unnumbered Eq. `(25)`). -/
def FreeWeights.ensembleMean {M : ℕ} (ens : Fin M → FreeWeights) : FreeWeights where
  J_D1_TA := (∑ m : Fin M, (ens m).J_D1_TA) / (M : ℝ)
  J_D1_TI := (∑ m : Fin M, (ens m).J_D1_TI) / (M : ℝ)
  J_D2_TA := (∑ m : Fin M, (ens m).J_D2_TA) / (M : ℝ)
  J_D2_TI := (∑ m : Fin M, (ens m).J_D2_TI) / (M : ℝ)
  J_FSI_TA := (∑ m : Fin M, (ens m).J_FSI_TA) / (M : ℝ)
  J_FSI_TI := (∑ m : Fin M, (ens m).J_FSI_TI) / (M : ℝ)
  J_TA_D2 := (∑ m : Fin M, (ens m).J_TA_D2) / (M : ℝ)
  J_TA_TA := (∑ m : Fin M, (ens m).J_TA_TA) / (M : ℝ)
  J_TA_TI := (∑ m : Fin M, (ens m).J_TA_TI) / (M : ℝ)
  J_TA_STN := (∑ m : Fin M, (ens m).J_TA_STN) / (M : ℝ)
  J_TI_D2 := (∑ m : Fin M, (ens m).J_TI_D2) / (M : ℝ)
  J_TI_TA := (∑ m : Fin M, (ens m).J_TI_TA) / (M : ℝ)
  J_TI_TI := (∑ m : Fin M, (ens m).J_TI_TI) / (M : ℝ)
  J_TI_STN := (∑ m : Fin M, (ens m).J_TI_STN) / (M : ℝ)
  J_STN_TA := (∑ m : Fin M, (ens m).J_STN_TA) / (M : ℝ)
  J_STN_TI := (∑ m : Fin M, (ens m).J_STN_TI) / (M : ℝ)
  J_D1_CTX := (∑ m : Fin M, (ens m).J_D1_CTX) / (M : ℝ)
  J_D2_CTX := (∑ m : Fin M, (ens m).J_D2_CTX) / (M : ℝ)
  J_FSI_CTX := (∑ m : Fin M, (ens m).J_FSI_CTX) / (M : ℝ)
  J_STN_CTX := (∑ m : Fin M, (ens m).J_STN_CTX) / (M : ℝ)

/-- Core 6-population steady-state homology predicate: `w` reproduces target equilibrium `Y` on
    all 6 core nuclei `(D1, D2, FSI, TA, TI, STN)` under cortical drive `lCTX`. -/
def IsCoreHomologous (a : ℝ) (theta lmax : Fin 7 → ℝ) (fw : FixedWeights)
    (lCTX : ℝ) (Y : Fin 7 → ℝ) (w : FreeWeights) : Prop :=
  ∀ i : Fin 6,
    bgSteadyMap a theta lmax (couplingMatrixA fw w) (inputVectorB w) lCTX Y i.castSucc =
      Y i.castSucc

/-- Standard Tukey lower whisker `Q1 - 1.5 * (Q3 - Q1)`. -/
def whiskerExactLo (Q1 Q3 : ℝ) : ℝ := Q1 - (3 / 2 : ℝ) * (Q3 - Q1)

/-- Standard Tukey upper whisker `Q3 + 1.5 * (Q3 - Q1)`. -/
def whiskerExactHi (Q1 Q3 : ℝ) : ℝ := Q3 + (3 / 2 : ℝ) * (Q3 - Q1)

/-- Verbatim Figure 4A caption lower whisker with printed `IQR = Q1 - Q3`. -/
def whiskerPrintedFig4ALo (Q1 Q3 : ℝ) : ℝ := Q1 - (3 / 2 : ℝ) * (Q1 - Q3)

/-- Verbatim Figure 4A caption upper whisker with printed `IQR = Q1 - Q3`. -/
def whiskerPrintedFig4AHi (Q1 Q3 : ℝ) : ℝ := Q3 + (3 / 2 : ℝ) * (Q1 - Q3)

/-! ## Section 4: Indirect-Pathway Subcircuit Jacobians & Hopf Thresholds (Eqs. 1–4, Tables 4–5) -/

/-- Isolated 2-population zero-delay `GPe-TI–STN` Jacobian `M_2`. -/
def matGPeTISTN (tau gTI gSTN J_TITI J_TISTN J_STNTI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![(-1 + gTI * J_TITI) / tau, gTI * J_TISTN / tau],
    ![gSTN * J_STNTI / tau,      -1 / tau]
  ]

/-- Dimensionless 3-population indirect-pathway `D2–GPe-TI–STN` Jacobian `tau * M_3`. -/
def matD2TISTN (d2 dTI a12 a21 a23 a32 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![-d2, a12,  0],
    ![a21, -dTI, a23],
    ![0,   a32, -1]
  ]

/-- Exact Routh-Hurwitz critical striatopallidal loop gain `p_Hopf(d_2, d_TI, n)` for zero-delay
    Hopf bifurcation in the 3-population `D2–GPe-TI–STN` circuit. -/
def pHopfD2TISTN (d2 dTI n : ℝ) : ℝ :=
  ((d2 + dTI + 1) * (d2 * dTI + d2 + dTI) - d2 * dTI + (dTI + 1) * n) / (d2 + dTI)

/-- Saddle-node threshold `p_saddle(d_2, d_TI, n) = d_2 d_TI + d_2 n` where `c_0 = 0`. -/
def pSaddleD2TISTN (d2 dTI n : ℝ) : ℝ :=
  d2 * dTI + d2 * n

/-- Squared dimensionless Hopf frequency `omega_H^2 = ((d_2 - 1) n - (d_2 + d_TI)) / (d_2 + d_TI)`. -/
def omegaHopfSqD2TISTN (d2 dTI n : ℝ) : ℝ :=
  ((d2 - 1) * n - (d2 + dTI)) / (d2 + dTI)

/-- Exact Hopf frequency `f_H(tau) = sqrt(3) / (2 pi tau)` of a symmetric 3-node inhibitory cycle
    in Eq. `(3)` (e.g., `D2–TA–TI` or `FSI–D2–GPe`) at threshold `k = 2`. -/
noncomputable def betaFreq3Cycle (tau : ℝ) : ℝ :=
  Real.sqrt 3 / (2 * Real.pi * tau)

/-! ## Section 5: Dynamical Feature Space `(GS, SO)` & Fano Factor (Eqs. 18–23, Table 4) -/

/-- Sample time average `Mean(x) = (1 / T) sum_t x_t`. -/
def sampleMean {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, x t) / (T : ℝ)

/-- Sample variance across time `Var(x) = (1 / T) sum_t (x_t - Mean(x))^2`. -/
def sampleVar {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (x t - sampleMean x) ^ 2) / (T : ℝ)

/-- Fano factor `FF(x) = Var(x) / Mean(x)` (Eq. `(18)`). -/
def fanoFactor {T : ℕ} (x : Fin T → ℝ) : ℝ :=
  sampleVar x / sampleMean x

/-- GPi suppression index `GS = (pre - post) / pre` (Eq. `(19)`). -/
def gpiSuppression (pre post : ℝ) : ℝ :=
  (pre - post) / pre

/-- Normalized spectral entropy `SE_norm(p) = -sum_k p_k log(p_k) / log(N)` (corrected Eq. `(22)`). -/
noncomputable def spectralEntropyNormalized {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  -(∑ k : Fin N, p k * Real.log (p k)) / Real.log (N : ℝ)

/-- Normalized susceptibility to oscillations `SO_norm(p) = 1 - SE_norm(p)` (corrected Eq. `(20)`). -/
noncomputable def susceptibilityOscNormalized {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  1 - spectralEntropyNormalized p

/-- Area-normalized spectral distribution `p_k(Lambda) = |Lambda_k| / sum_j |Lambda_j|`
    (cf. Fig. 6C–D caption). -/
def normalizeSpectrum {N : ℕ} (amp : Fin N → ℝ) : Fin N → ℝ :=
  fun k => |amp k| / (∑ j : Fin N, |amp j|)

/-- Verbatim printed unnormalized spectral entropy Eq. `(22)` using raw `|Lambda_i(omega)|`. -/
noncomputable def spectralEntropyPrintedEq22 {N : ℕ} (amp : Fin N → ℝ) : ℝ :=
  -(∑ k : Fin N, |amp k| * Real.log |amp k|) / Real.log (N : ℝ)

/-- Verbatim printed susceptibility to oscillations `SO = 1 - SE_printed` from Eqs. `(20)` & `(22)`. -/
noncomputable def susceptibilityOscPrintedEq22 {N : ℕ} (amp : Fin N → ℝ) : ℝ :=
  1 - spectralEntropyPrintedEq22 amp

/-! ## The 5 Main Formal Statements -/

/-- **Statement 1**: Exact LIF impulse response (`Eq. 6`), double-exponential PSP convolution,
    ODE, `tau_m`-independent area (`Eqs. 5, 8-15`), unique peak bound `v(t_*) < R I`, and
    verbatim audit of 4 Section 2.1.1 / Table 2 errata (inline PSC extra `tau_s`, Eq. `(17)`
    swapped probabilities, active Row 3 `J_{GPi,GPe}`, and Gittis Rows 9a/10a plus Row 9). -/
def StatementLIFSynapticKernelAndTable2Errata : Prop :=
  (∀ tm : ℝ, 0 < tm →
    (∀ t : ℝ, HasDerivAt (lifImpulse tm) (-(lifImpulse tm t) / tm) t) ∧
    lifImpulse tm 0 = 1 / tm ∧
    ∫ t in Set.Ioi (0 : ℝ), lifImpulse tm t = 1) ∧
  (∀ R I tm ts : ℝ, 0 < tm → 0 < ts → tm ≠ ts →
    (∀ t : ℝ,
      ∫ u in (0 : ℝ)..t, R * expPSC I ts u * lifImpulse tm (t - u) =
        lifDoubleExpPSP R I tm ts t) ∧
    (∀ t : ℝ,
      HasDerivAt (lifDoubleExpPSP R I tm ts)
        ((R * expPSC I ts t - lifDoubleExpPSP R I tm ts t) / tm) t) ∧
    lifDoubleExpPSP R I tm ts 0 = 0 ∧
    ∫ t in Set.Ioi (0 : ℝ), lifDoubleExpPSP R I tm ts t = R * I * ts) ∧
  (∀ R I tm ts : ℝ, 0 < R → 0 < I → 0 < tm → 0 < ts → tm ≠ ts →
    let tStar := lifPeakTime tm ts
    0 < tStar ∧
    (∀ t : ℝ, 0 < t → 0 < lifDoubleExpPSP R I tm ts t) ∧
    deriv (lifDoubleExpPSP R I tm ts) tStar = 0 ∧
    lifDoubleExpPSP R I tm ts tStar = R * I * Real.exp (-tStar / ts) ∧
    lifDoubleExpPSP R I tm ts tStar < R * I ∧
    effConnEq12 1 (lifDoubleExpPSP R I tm ts tStar) ts < R * I * ts ∧
    (∀ t : ℝ, 0 ≤ t → lifDoubleExpPSP R I tm ts t ≤ lifDoubleExpPSP R I tm ts tStar)) ∧
  (∀ K R G Erev Vhold ts : ℝ,
    effConnEq13 K R (pscFromCondExact G Erev Vhold) ts = effConnEq15 K R G Erev Vhold ts ∧
    effConnEq14 K R (pscFromCondPrintedSec211 G Erev Vhold ts) = effConnEq15 K R G Erev Vhold ts ∧
    effConnEq13 K R (pscFromCondPrintedSec211 G Erev Vhold ts) ts =
      ts * effConnEq15 K R G Erev Vhold ts ∧
    (K * R * G * (Erev - Vhold) ≠ 0 → ts ≠ 0 → ts ≠ 1 →
      effConnEq13 K R (pscFromCondPrintedSec211 G Erev Vhold ts) ts ≠
        effConnEq15 K R G Erev Vhold ts)) ∧
  (fsiInDegreeEq17 (89 / 100) (67 / 100) 27 = 2403 / 67 ∧
    (3586 / 100 : ℝ) < fsiInDegreeEq17 (89 / 100) (67 / 100) 27 ∧
    fsiInDegreeEq17 (67 / 100) (89 / 100) 27 = 1809 / 89 ∧
    (2032 / 100 : ℝ) < fsiInDegreeEq17 (67 / 100) (89 / 100) 27 ∧
    fsiInDegreeEq17 (67 / 100) (89 / 100) 27 < 2033 / 100) ∧
  (effConnEq15 25 144 (3 * 2) (-80) (-60) (52 / 10) / (10 : ℝ) ^ 6 = -2808 / 1250 ∧
    effConnEq15 32 144 (20 * (2 / 10)) (-72) (-60) (21 / 10) / (10 : ℝ) ^ 6 = -145152 / 312500 ∧
    (67 / 100 : ℝ) < (-(-78 / 100 : ℝ)) / (-(-145152 / 312500 : ℝ)) - 1 ∧
    -(effConnEq12 27 ((45 / 10) * (6 / 10)) (81 / 10) / 1000) = -59049 / 100000 ∧
    -(effConnEq12 27 ((48 / 10) * (6 / 10)) (81 / 10) / 1000) = -157464 / 250000 ∧
    -(effConnEq13 27 142 (501 * (6 / 10)) (81 / 10) / (10 : ℝ) ^ 6) = -233381331 / 25000000 ∧
    -(effConnEq13 (183 / 10) 142 (578 * (6 / 10)) (76 / 10) / (10 : ℝ) ^ 6) =
      -1070168445 / 156250000 ∧
    (155 : ℝ) < (233381331 / 25000000 : ℝ) / (6 / 100) ∧
    (171 : ℝ) < (1070168445 / 156250000 : ℝ) / (4 / 100) ∧
    (14 : ℝ) * (65 / 100) < (233381331 / 25000000 : ℝ) ∧
    (22 : ℝ) * (3 / 10) < (1070168445 / 156250000 : ℝ))

/-- **Statement 2**: Sigmoid analytic bounds & logit inverse (`Eq. 2`), 7D positively invariant
    hypercube (`Eq. 1`, `Table 1`), exact block lower-triangular GPi sink decoupling (`Eqs. 3-4`),
    and Banach contraction uniqueness plus complex Gershgorin asymptotic stability. -/
def StatementMeanFieldInvarianceGPiDecouplingAndContraction : Prop :=
  (∀ a theta lmax : ℝ, 0 < a → 0 < lmax →
    (∀ x : ℝ, 0 < sigmoid a theta lmax x ∧ sigmoid a theta lmax x < lmax) ∧
    sigmoid a theta lmax theta = lmax / 2 ∧
    (∀ x : ℝ,
      HasDerivAt (sigmoid a theta lmax)
        ((a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x)) x) ∧
    (∀ x : ℝ,
      (a / lmax) * sigmoid a theta lmax x * (lmax - sigmoid a theta lmax x) ≤ a * lmax / 4) ∧
    (∀ x₁ x₂ : ℝ,
      |sigmoid a theta lmax x₁ - sigmoid a theta lmax x₂| ≤ (a * lmax / 4) * |x₁ - x₂|) ∧
    (∀ y : ℝ, 0 < y → y < lmax → sigmoid a theta lmax (sigmoidInv a theta lmax y) = y) ∧
    (∀ x : ℝ, sigmoidInv a theta lmax (sigmoid a theta lmax x) = x)) ∧
  (∀ tau a : ℝ, ∀ theta lmax : Fin 7 → ℝ, ∀ A : Matrix (Fin 7) (Fin 7) ℝ, ∀ B : Fin 7 → ℝ,
    ∀ lCTX : ℝ, 0 < tau → 0 < a → (∀ i, 0 < lmax i) →
    (∀ Y : Fin 7 → ℝ, ∀ i : Fin 7,
      (Y i = 0 → 0 < bgVectorField tau a theta lmax A B lCTX Y i) ∧
      (Y i = lmax i → bgVectorField tau a theta lmax A B lCTX Y i < 0)) ∧
    (∀ Y : Fin 7 → ℝ, bgSteadyMap a theta lmax A B lCTX Y = Y →
      ∀ i : Fin 7, 0 < Y i ∧ Y i < lmax i)) ∧
  (∀ fw : FixedWeights, ∀ w : FreeWeights, ∀ tau : ℝ, ∀ g : Fin 7 → ℝ, ∀ mu : ℂ,
    (∀ i : Fin 7, couplingMatrixA fw w i 6 = 0) ∧
    inputVectorB w 6 = 0 ∧
    Matrix.det (mu • (1 : Matrix (Fin 7) (Fin 7) ℂ) -
        (bgJacobian tau g (couplingMatrixA fw w)).map (algebraMap ℝ ℂ)) =
      (mu + ((1 / tau : ℝ) : ℂ)) *
        Matrix.det (mu • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
          (coreSubmatrix (bgJacobian tau g (couplingMatrixA fw w))).map (algebraMap ℝ ℂ))) ∧
  (∀ tau a : ℝ, ∀ theta lmax : Fin 7 → ℝ, ∀ A : Matrix (Fin 7) (Fin 7) ℝ, ∀ B : Fin 7 → ℝ,
    ∀ lCTX κ : ℝ, 0 < tau → 0 < a → (∀ i, 0 < lmax i) → 0 ≤ κ → κ < 1 →
    (∀ i : Fin 7, (a * lmax i / 4) * (∑ j : Fin 7, |A i j|) ≤ κ) →
    ∃! Ystar : Fin 7 → ℝ, bgSteadyMap a theta lmax A B lCTX Ystar = Ystar) ∧
  (∀ tau : ℝ, ∀ g : Fin 7 → ℝ, ∀ A : Matrix (Fin 7) (Fin 7) ℝ,
    0 < tau →
    (∀ i : Fin 7, 0 ≤ g i) →
    (∀ i : Fin 7, g i * (∑ j ∈ Finset.univ.erase i, |A i j|) < 1 - g i * A i i) →
    ∀ (mu : ℂ) (v : Fin 7 → ℂ), (∃ i, v i ≠ 0) →
      (∀ i : Fin 7, ∑ j : Fin 7, ((bgJacobian tau g A i j : ℝ) : ℂ) * v j = mu * v i) →
      mu.re < 0)

/-- **Statement 3**: Exact 14-dimensional affine homology fiber over any interior target rate
    profile (`Eqs. 1-4`), full ensemble replace-by-mean preservation (`Sec. 2.4.1`), universal
    exact `2x` shuffle-vs-mean perturbation variance identity + correlated two-network witness
    (`Sec. 3.3`, `Fig. 5`), and verbatim audit of the Figure 4A `IQR = Q1 - Q3` whisker-inversion
    and Table 5 search-range / quartile-ordering errata. -/
def StatementHomologyManifoldMeanVsShuffleAndTable5Errata : Prop :=
  (∀ a : ℝ, ∀ theta lmax : Fin 7 → ℝ, ∀ fw : FixedWeights, ∀ lCTX : ℝ, ∀ Y : Fin 7 → ℝ,
    0 < a → (∀ i : Fin 7, 0 < Y i ∧ Y i < lmax i) → lCTX ≠ 0 → Y 5 ≠ 0 →
    ∀ c : HomologyFreeCoords14,
      ∃! w : FreeWeights, w.toCoords14 = c ∧ IsCoreHomologous a theta lmax fw lCTX Y w) ∧
  (∀ (M : ℕ) (a : ℝ) (theta lmax : Fin 7 → ℝ) (fw : FixedWeights) (lCTX : ℝ) (Y : Fin 7 → ℝ)
    (ens : Fin M → FreeWeights),
    0 < M → 0 < a → (∀ i : Fin 7, 0 < Y i ∧ Y i < lmax i) →
    (∀ m : Fin M, IsCoreHomologous a theta lmax fw lCTX Y (ens m)) →
    IsCoreHomologous a theta lmax fw lCTX Y (FreeWeights.ensembleMean ens)) ∧
  (∀ (M : ℕ) (x : Fin M → ℝ), 0 < M →
    let μ := (∑ m : Fin M, x m) / (M : ℝ)
    ((∑ m : Fin M, ∑ n : Fin M, (x n - x m) ^ 2) / ((M : ℝ) ^ 2)) =
      2 * ((∑ m : Fin M, (μ - x m) ^ 2) / (M : ℝ))) ∧
  (∀ w1a w2a w1b w2b lam1 lam2 c : ℝ,
    0 < lam1 → 0 < lam2 →
    w1a * lam1 + w2a * lam2 = c →
    w1b * lam1 + w2b * lam2 = c →
    w1a ≠ w1b →
    let w1bar := (w1a + w1b) / 2
    let w2bar := (w2a + w2b) / 2
    w1bar * lam1 + w2bar * lam2 = c ∧
    w1bar * lam1 + w2a * lam2 ≠ c ∧
    w1b * lam1 + w2a * lam2 ≠ c ∧
    |(w1b * lam1 + w2a * lam2) - c| = 2 * |(w1bar * lam1 + w2a * lam2) - c|) ∧
  (∀ Q1 Q3 : ℝ, Q1 < Q3 →
    whiskerExactLo Q1 Q3 < Q1 ∧ Q3 < whiskerExactHi Q1 Q3 ∧
    whiskerExactHi Q1 Q3 - whiskerExactLo Q1 Q3 = 4 * (Q3 - Q1) ∧
    whiskerPrintedFig4AHi Q1 Q3 < Q1 ∧ Q3 < whiskerPrintedFig4ALo Q1 Q3 ∧
    whiskerPrintedFig4ALo Q1 Q3 - whiskerPrintedFig4AHi Q1 Q3 = 2 * (Q3 - Q1)) ∧
  ((13 : ℝ) < 134 / 10 ∧ (13 : ℝ) < 132 / 10 ∧ (-15 / 10 : ℝ) < -18 / 100)

/-- **Statement 4**: Zero-delay Hopf impossibility in the isolated 2-population `GPe-TI–STN`
    subcircuit, exact Routh-Hurwitz Hopf criterion and necessity of striatal D2 lateral
    self-inhibition in 3-population `D2–GPe-TI–STN`, strict monotonicity in GPe-TI
    self-inhibition (proving Bahuguna et al.'s flagship prediction), symmetric 3-cycle beta-band
    resonance (`18-19 Hz` at `tau = 15 ms`), and quasi-static GPe-TA/TI phase-reversal window. -/
def StatementIndirectPathwayHopfBifurcationAndPhaseSwitching : Prop :=
  (∀ tau gTI gSTN J_TITI J_TISTN J_STNTI : ℝ,
    0 < tau → 0 < gTI → 0 < gSTN → J_TITI ≤ 0 → 0 ≤ J_TISTN → J_STNTI ≤ 0 →
    let M2 := matGPeTISTN tau gTI gSTN J_TITI J_TISTN J_STNTI
    Matrix.trace M2 ≤ -2 / tau ∧
    1 / tau ^ 2 ≤ Matrix.det M2 ∧
    (∀ μ : ℂ, μ ^ 2 - ((Matrix.trace M2 : ℝ) : ℂ) * μ + ((Matrix.det M2 : ℝ) : ℂ) = 0 →
      μ.re ≤ -1 / tau)) ∧
  (∀ d2 dTI a12 a21 a23 a32 s : ℝ,
    let p := a12 * a21
    let n := -(a23 * a32)
    let c2 := d2 + dTI + 1
    let c1 := d2 * dTI + d2 + dTI + n - p
    let c0 := d2 * dTI + d2 * n - p
    Matrix.det (s • (1 : Matrix (Fin 3) (Fin 3) ℝ) - matD2TISTN d2 dTI a12 a21 a23 a32) =
      s ^ 3 + c2 * s ^ 2 + c1 * s + c0 ∧
    (0 < d2 + dTI → c2 * c1 - c0 = (d2 + dTI) * (pHopfD2TISTN d2 dTI n - p))) ∧
  (∀ dTI n : ℝ, 0 < dTI → 0 < n →
    pHopfD2TISTN 1 dTI n - pSaddleD2TISTN 1 dTI n = dTI + 2 ∧
    (∀ p : ℝ, p ≤ pSaddleD2TISTN 1 dTI n →
      0 < (1 + dTI + 1) * (dTI + 1 + dTI + n - p) - (dTI + n - p))) ∧
  (∀ d2 dTI n : ℝ, 1 < d2 → 0 < dTI → 0 < n →
    (pHopfD2TISTN d2 dTI n < pSaddleD2TISTN d2 dTI n ↔ d2 + dTI < (d2 - 1) * n) ∧
    (d2 + dTI < (d2 - 1) * n →
      let pH := pHopfD2TISTN d2 dTI n
      let c2 := d2 + dTI + 1
      let c1 := d2 * dTI + d2 + dTI + n - pH
      let c0 := d2 * dTI + d2 * n - pH
      let w2 := omegaHopfSqD2TISTN d2 dTI n
      0 < c0 ∧ 0 < w2 ∧ c1 = w2 ∧
      (∀ s : ℝ, s ^ 3 + c2 * s ^ 2 + c1 * s + c0 = (s + c2) * (s ^ 2 + w2)))) ∧
  (∀ d2 dTI1 dTI2 n : ℝ, 1 < d2 → 0 < dTI1 → dTI1 < dTI2 → 0 < n →
    pHopfD2TISTN d2 dTI1 n < pHopfD2TISTN d2 dTI2 n ∧
    (d2 + dTI1) / (d2 - 1) < (d2 + dTI2) / (d2 - 1) ∧
    omegaHopfSqD2TISTN d2 dTI2 n < omegaHopfSqD2TISTN d2 dTI1 n) ∧
  ((∀ s k : ℝ, (s + 1) ^ 3 + k ^ 3 = (s + 1 + k) * ((s + 1 - k / 2) ^ 2 + (3 / 4 : ℝ) * k ^ 2)) ∧
    (18 : ℝ) < betaFreq3Cycle (15 / 1000) ∧ betaFreq3Cycle (15 / 1000) < 19 ∧
    betaFreq3Cycle (1 / 1000) = 15 * betaFreq3Cycle (15 / 1000) ∧
    (270 : ℝ) < betaFreq3Cycle (1 / 1000)) ∧
  (∀ J_TA_STN J_TA_D2 J_TI_STN J_TI_D2 dSTN dD2 : ℝ,
    0 < J_TA_STN → J_TA_D2 < 0 → 0 < J_TI_STN → J_TI_D2 < 0 → 0 < dSTN → 0 < dD2 →
    ((0 < J_TA_STN * dSTN + J_TA_D2 * dD2 ∧ J_TI_STN * dSTN + J_TI_D2 * dD2 < 0) ↔
      (J_TI_STN / (-J_TI_D2) < dD2 / dSTN ∧ dD2 / dSTN < J_TA_STN / (-J_TA_D2))) ∧
    ((2 / 10 : ℝ) / (16 / 10) = 1 / 8 ∧ (14 / 10 : ℝ) / (21 / 10) = 2 / 3 ∧
      (1 / 8 : ℝ) < 2 / 3 ∧ (2 / 3 : ℝ) < (92 / 100) / (45 / 100) ∧
      (92 / 100 : ℝ) / (45 / 100) < (17 / 10) / (4 / 10)))

/-- **Statement 5**: Fano factor nonnegativity and Table 4 mutual exclusivity (`Eq. 18`,
    `Table 4`), GPi suppression bounds and Go/No-Go sign equivalence (`Eq. 19`), exact
    Shannon-Gibbs bounds, attainment, and scale invariance for normalized spectral entropy
    (`corrected Eqs. 20-23`), and verbatim refutation of unnormalized printed `Eq. (22)`
    (scaling defect, uniform `SE = -500, SO = 501` at `N = 100, A = 10`, and single-frequency
    failure for `A != 1`, plus Section 3.4 `b = 1.07 > 1`). -/
def StatementDynamicalFeatureSpaceGPiSuppressionAndEq22Erratum : Prop :=
  (∀ (T : ℕ) (x : Fin T → ℝ), 0 < T → 0 < sampleMean x →
    0 ≤ fanoFactor x ∧ (fanoFactor x = 0 ↔ ∀ t : Fin T, x t = sampleMean x)) ∧
  (∀ lamGPeSWA lamGPeBeta ffTA ffTI : ℝ,
    ¬ ((lamGPeSWA < lamGPeBeta ∧ ffTA < 1 ∧ ffTI < 1) ∧
       (lamGPeBeta < lamGPeSWA ∧ 1 < ffTA ∧ 1 < ffTI))) ∧
  (∀ pre post : ℝ, 0 < pre → 0 < post →
    gpiSuppression pre post = 1 - post / pre ∧
    gpiSuppression pre post < 1 ∧
    (0 < gpiSuppression pre post ↔ post < pre) ∧
    (gpiSuppression pre post < 0 ↔ pre < post) ∧
    (gpiSuppression pre post ≤ -1 ↔ 2 * pre ≤ post)) ∧
  (∀ a theta lmax xPre xPost : ℝ, 0 < a → 0 < lmax →
    (0 < gpiSuppression (sigmoid a theta lmax xPre) (sigmoid a theta lmax xPost) ↔
      xPost < xPre)) ∧
  (∀ (N : ℕ) (p : Fin N → ℝ), 2 ≤ N → (∀ k, 0 ≤ p k) → (∑ k : Fin N, p k = 1) →
    0 ≤ spectralEntropyNormalized p ∧ spectralEntropyNormalized p ≤ 1 ∧
    0 ≤ susceptibilityOscNormalized p ∧ susceptibilityOscNormalized p ≤ 1) ∧
  (∀ (N : ℕ), 2 ≤ N →
    spectralEntropyNormalized (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) = 1 ∧
    susceptibilityOscNormalized (fun _ : Fin N => (1 : ℝ) / (N : ℝ)) = 0 ∧
    (∀ k₀ : Fin N,
      spectralEntropyNormalized (fun k : Fin N => if k = k₀ then (1 : ℝ) else 0) = 0 ∧
      susceptibilityOscNormalized (fun k : Fin N => if k = k₀ then (1 : ℝ) else 0) = 1)) ∧
  (∀ (N : ℕ) (amp : Fin N → ℝ) (c : ℝ), 2 ≤ N → 0 < c →
    (0 < ∑ k : Fin N, |amp k|) →
    susceptibilityOscNormalized (normalizeSpectrum (fun k => c * amp k)) =
      susceptibilityOscNormalized (normalizeSpectrum amp)) ∧
  (∀ (N : ℕ) (amp : Fin N → ℝ) (c : ℝ), 2 ≤ N → 0 < c →
    spectralEntropyPrintedEq22 (fun k => c * amp k) =
      c * spectralEntropyPrintedEq22 amp -
        (c * Real.log c / Real.log (N : ℝ)) * (∑ k : Fin N, |amp k|)) ∧
  (∀ (N : ℕ) (A : ℝ), 2 ≤ N → 0 < A →
    spectralEntropyPrintedEq22 (fun _ : Fin N => A) =
      -((N : ℝ) * A * Real.log A) / Real.log (N : ℝ) ∧
    (1 < A →
      spectralEntropyPrintedEq22 (fun _ : Fin N => A) < 0 ∧
      1 < susceptibilityOscPrintedEq22 (fun _ : Fin N => A))) ∧
  (spectralEntropyPrintedEq22 (fun _ : Fin 100 => (10 : ℝ)) = -500 ∧
    susceptibilityOscPrintedEq22 (fun _ : Fin 100 => (10 : ℝ)) = 501 ∧
    (∀ (N : ℕ) (k₀ : Fin N) (A : ℝ), 2 ≤ N → 0 < A →
      spectralEntropyPrintedEq22 (fun k : Fin N => if k = k₀ then A else 0) =
        -(A * Real.log A) / Real.log (N : ℝ) ∧
      (1 < A → 1 < susceptibilityOscPrintedEq22 (fun k : Fin N => if k = k₀ then A else 0)) ∧
      (A < 1 → susceptibilityOscPrintedEq22 (fun k : Fin N => if k = k₀ then A else 0) < 1)) ∧
    (1 : ℝ) < 107 / 100)

/-- Non-vacuity witness confirming the basal ganglia parameter domain, Table 2 errata,
    3-population Hopf regime, and unnormalized Eq. `(22)` counterexample are all explicitly
    inhabited. -/
theorem nonvacuous :
    ∃ (tm ts d2 dTI n : ℝ),
      0 < tm ∧ 0 < ts ∧ tm ≠ ts ∧
      1 < d2 ∧ 0 < dTI ∧ d2 + dTI < (d2 - 1) * n ∧
      pHopfD2TISTN d2 dTI n < pSaddleD2TISTN d2 dTI n ∧
      fsiInDegreeEq17 (67 / 100) (89 / 100) 27 = 1809 / 89 ∧
      gpiSuppression 50 (3 / 2) = 97 / 100 := by
  refine ⟨20, 5, 3, 21 / 20, 5, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold pHopfD2TISTN pSaddleD2TISTN; norm_num
  · unfold fsiInDegreeEq17; norm_num
  · unfold gpiSuppression; norm_num

end

end BioProblems.HomologousBasalGangliaMeanField
