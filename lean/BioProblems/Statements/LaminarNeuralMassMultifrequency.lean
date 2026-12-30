import Mathlib

/-!
# Emergence of Multifrequency Activity in a Laminar Neural Mass Model

Formal specification for R. de Palma Aristides, P. Clusella, R. Sanchez-Todo,
G. Ruffini, and J. Garcia-Ojalvo (2026), *PLOS Computational Biology*
(DOI:10.1371/journal.pcbi.1014022, PMID:41931533, PMC13075798).

Encodes and audits all core equations, bifurcation structures, PV-dysfunction
mechanisms, and verified published errata of the 10-dimensional Laminar Neural
Mass Model (LaNMM):

1. **Synaptic Alpha-Kernel, Frequency Response & Table 1 Sigmoid-Slope Audit
   (`Eqs. (1)-(4), Fig. 2, Table 1`)**: exact second-order Green-function ODE
   `(d^2/dt^2 + 2 a d/dt + a^2) h = 0` with `h(0) = 0`, `h'(0) = A a`, peak at
   `t = 1/a` with `h(1/a) = A / e`, total impulse integral (DC gain) `A / a`,
   exact Fourier transfer magnitude `|H(j omega)| = |A| a / (a^2 + omega^2)`
   with half-power cutoff `omega_{-3dB}^2 = (sqrt 2 - 1) a^2`, exact Table 1
   laminar filter ordering (AMPA strictly weakest at all frequencies; fast GABA
   overtakes slow GABA iff `omega^2 > 6680`, i.e., `f > 13.008 Hz`), and
   verbatim audit of Table 1's description of `r` as the sigmoid slope at `v0`
   (`sigma'(v0) = phi0 * r / 2 = 7/10 != 14/25 = r`).
2. **10D Equilibrium Reduction, Global PV Uniqueness & Input-Scaling Audit
   (`Eqs. (5a)-(5j), Table 1, Sects. 3.1-3.2`)**: exact admissible equilibrium
   box, global existence and uniqueness of `y5*(y1, y4)` with strict antitonicity
   in `(y1, y4)`, exact iff-equivalence between 10D equilibria and the 2D
   parameterization `(phi_e1, phi_e2) = Phi(y1, y4)` on `(0, 2 phi0 A_A / a_A)^2`,
   and verbatim audit of the `phi_e1` mV-vs-Hz scaling inconsistency (raw
   `phi_e1 >= 107` in Eq. (5b) with `C3 = 1` forces `v1 > 32 mV`, exponential
   saturation `s1 < 10^-5`, and `D_JR(0) > a_A^4 a_Gs^2 / 2 > 0`, refuting any
   unscaled SNIC fold at `107`).
3. **10D Jacobian Factorization, Saddle-Node Identity & Sect. 3.2 Spectrum Audit
   (`Eqs. (5a)-(5j), Sect. 3.2`)**: exact uniform phase-space divergence
   `tr(J10) = -(6 a_A + 2 a_Gs + 2 a_Gf)` (`-1140 s^-1` for Table 1), exact
   10D characteristic-polynomial decomposition into deep Jansen-Rit `D_JR`,
   superficial PING `D_PING`, and cross-laminar coupling (exact laminar
   splitting when `C11 = 0` or `C12 = C13 = 0`), exact saddle-node determinant
   identity `det(J10) = a_A^4 A_A^2 a_Gs^2 a_Gf^2 C3 C8 s1 s4 Delta_PV det(DPhi)`,
   and formal refutation of Sect. 3.2's claim of 3 complex pairs + 2 real
   eigenvalues (`2*3 + 2 = 8 != 10 = deg P10`).
4. **Verbatim Eq. (5j) Damping Typo & Universal PING Destabilization Audit
   (`Eq. (5j)`)**: proves that verbatim Eq. (5j) (`-2 a_Gf y10_dot` instead of
   `-2 a_Gf y10`) eliminates PV damping (`tr(J10_verb) = -700 s^-1` vs `-1140`),
   converts the isolated PV oscillator into a conservative Hamiltonian system,
   and satisfies `H3_verb = -4 a_A^2 gamma_c / (1 + 2 a_Gf) < 0` identically
   for every valid parameter set and state — proving via the full monic-quartic
   Routh-Hurwitz equivalence that NO equilibrium of verbatim 4D PING can EVER
   be Hurwitz-stable, while corrected 4D PING on Table 1 is strictly
   Hurwitz-stable at resting slopes (`s4 = s5 = 1/100`).
5. **Alzheimer's PV Dysfunction Gamma-Extinction Threshold & Alpha-Gamma Separation
   (`Sect. 3.3, Fig. 10`)**: proves the exact sum-of-squares decomposition of
   the 4D PING Hurwitz determinant `H3`, derives the exact sharp gamma-Hopf
   extinction threshold `C7_extinct = 8 a_Gf C10 / (phi0 r A_A C9)` (`17600/91
   approx 193.41` for Table 1) — below which `H3 > 0` globally (zero Hopf
   bifurcations at any input) and above which Hopf instability is achieved at an
   explicit admissible slope witness — proves exact real/damped factorization
   at complete PV loss `C7 = 0` with `P2` self-excitatory bistability (`C6 = 70
   > 4000/91`), proves the exact PING Hopf frequency law and Table 1 gamma band
   bounds, and proves slow SST inhibition is strictly necessary for deep-layer
   Jansen-Rit Hopf oscillations with natural frequency-squared ratio
   `omega_PING0^2 / omega_JRinh^2 = a_Gf / a_Gs = 22/5`.
-/

namespace BioProblems.LaminarNeuralMassMultifrequency

open Matrix Polynomial

/-- Parameters of the 5-population Laminar Neural Mass Model (Table 1 of
    de Palma Aristides et al., 2026). Note `AGs < 0` and `AGf < 0` encode
    inhibitory GABA_s (SST) and GABA_f (PV) synaptic gains verbatim. -/
structure LaNMMParams where
  AA : ℝ
  AGs : ℝ
  AGf : ℝ
  aA : ℝ
  aGs : ℝ
  aGf : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  C4 : ℝ
  C5 : ℝ
  C6 : ℝ
  C7 : ℝ
  C8 : ℝ
  C9 : ℝ
  C10 : ℝ
  C11 : ℝ
  C12 : ℝ
  C13 : ℝ
  v0 : ℝ
  v0P2 : ℝ
  phi0 : ℝ
  r : ℝ

/-- Biophysical admissibility of LaNMM parameters: positive AMPA gain, strictly
    negative slow/fast GABA gains, positive synaptic rate constants, positive
    sigmoid parameters, and nonnegative connectivity weights (with positive
    external input gains `C3, C8` and positive core PING/JR couplings). -/
def LaNMMParams.Valid (P : LaNMMParams) : Prop :=
  0 < P.AA ∧ P.AGs < 0 ∧ P.AGf < 0 ∧
  0 < P.aA ∧ 0 < P.aGs ∧ 0 < P.aGf ∧
  0 ≤ P.C1 ∧ 0 ≤ P.C2 ∧ 0 < P.C3 ∧ 0 ≤ P.C4 ∧ 0 ≤ P.C5 ∧
  0 ≤ P.C6 ∧ 0 ≤ P.C7 ∧ 0 < P.C8 ∧ 0 < P.C9 ∧ 0 < P.C10 ∧
  0 ≤ P.C11 ∧ 0 ≤ P.C12 ∧ 0 ≤ P.C13 ∧
  0 < P.phi0 ∧ 0 < P.r

/-- Exact published Table 1 parameters of de Palma Aristides et al. (2026). -/
noncomputable def table1LaNMM : LaNMMParams :=
  { AA := 13 / 4, AGs := -22, AGf := -30,
    aA := 100, aGs := 50, aGf := 220,
    C1 := 108, C2 := 337 / 10, C3 := 1, C4 := 135, C5 := 135 / 4,
    C6 := 70, C7 := 550, C8 := 1, C9 := 200, C10 := 100,
    C11 := 80, C12 := 200, C13 := 30,
    v0 := 6, v0P2 := 1, phi0 := 5 / 2, r := 14 / 25 }

/-- Synaptic alpha-kernel `h(t) = A a t exp(-a t)` for `t >= 0` (Eq. (2)). -/
noncomputable def alphaKernel (A a t : ℝ) : ℝ :=
  A * a * t * Real.exp (-a * t)

/-- First derivative of `alphaKernel A a` with respect to time `t`. -/
noncomputable def alphaKernelDeriv (A a t : ℝ) : ℝ :=
  A * a * (1 - a * t) * Real.exp (-a * t)

/-- Second derivative of `alphaKernel A a` with respect to time `t`. -/
noncomputable def alphaKernelDeriv2 (A a t : ℝ) : ℝ :=
  A * a ^ 2 * (a * t - 2) * Real.exp (-a * t)

/-- Antiderivative `F(t) = -(A / a) (1 + a t) exp(-a t)` of `alphaKernel A a t`. -/
noncomputable def alphaKernelAntideriv (A a t : ℝ) : ℝ :=
  -(A / a) * (1 + a * t) * Real.exp (-a * t)

/-- Complex Fourier frequency response `H(j omega) = A a / (a + j omega)^2` (Sect. 2.1). -/
noncomputable def freqResponse (A a omega : ℝ) : ℂ :=
  ((A * a : ℝ) : ℂ) / (((a : ℂ) + Complex.I * (omega : ℂ)) ^ 2)

/-- Exact real magnitude `|H(j omega)| = |A| a / (a^2 + omega^2)`. -/
noncomputable def freqResponseMag (A a omega : ℝ) : ℝ :=
  |A| * a / (a ^ 2 + omega ^ 2)

/-- Logistic firing-rate sigmoid `sigma(v) = 2 phi0 / (1 + exp(r (v0 - v)))` (Eq. (3)). -/
noncomputable def sigma (phi0 r v0 v : ℝ) : ℝ :=
  2 * phi0 / (1 + Real.exp (r * (v0 - v)))

/-- Derivative `sigma'(v) = 2 phi0 r exp(r(v0 - v)) / (1 + exp(r(v0 - v)))^2`. -/
noncomputable def sigmaDeriv (phi0 r v0 v : ℝ) : ℝ :=
  2 * phi0 * r * Real.exp (r * (v0 - v)) / (1 + Real.exp (r * (v0 - v))) ^ 2

/-- Inverse of `y = (A / a) sigma(v)` for excitatory populations (`A > 0`, `0 < y < 2 phi0 A / a`). -/
noncomputable def invExcitatory (A a phi0 r v0 y : ℝ) : ℝ :=
  v0 - (1 / r) * Real.log ((2 * phi0 * A - a * y) / (a * y))

/-- Upper bound `Y_max = 2 phi0 A_A / a_A` on equilibrium excitatory potentials `y1, y2, y4`. -/
noncomputable def yExcitMax (P : LaNMMParams) : ℝ :=
  2 * P.phi0 * P.AA / P.aA

/-- Maximum sigmoid slope `s_max = phi0 * r / 2 = sigma'(v0)`. -/
noncomputable def sigmaSlopeMax (P : LaNMMParams) : ℝ :=
  P.phi0 * P.r / 2

/-- Equilibrium condition for the 10-dimensional LaNMM ODE system Eq. (5a)-(5j)
    (identical for corrected and verbatim Eq. (5j) because `y10 = y10_dot = 0` at rest). -/
def IsLaNMMEquilibrium (P : LaNMMParams) (phie1 phie2 : ℝ)
    (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ) : Prop :=
  y6 = 0 ∧ y7 = 0 ∧ y8 = 0 ∧ y9 = 0 ∧ y10 = 0 ∧
  P.aA * P.AA * sigma P.phi0 P.r P.v0 (P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4) -
    2 * P.aA * y6 - P.aA ^ 2 * y1 = 0 ∧
  P.aA * P.AA * sigma P.phi0 P.r P.v0 (P.C4 * y1) -
    2 * P.aA * y7 - P.aA ^ 2 * y2 = 0 ∧
  P.aGs * P.AGs * sigma P.phi0 P.r P.v0 (P.C5 * y1) -
    2 * P.aGs * y8 - P.aGs ^ 2 * y3 = 0 ∧
  P.aA * P.AA * sigma P.phi0 P.r P.v0P2 (P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1) -
    2 * P.aA * y9 - P.aA ^ 2 * y4 = 0 ∧
  P.aGf * P.AGf * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1) -
    2 * P.aGf * y10 - P.aGf ^ 2 * y5 = 0

/-- Implicit PV equilibrium residual `G_PV(y1, y4, y5) = y5 - (AGf/aGf) sigma_PV(...)`. -/
noncomputable def pvEqResidual (P : LaNMMParams) (y1 y4 y5 : ℝ) : ℝ :=
  y5 - (P.AGf / P.aGf) * sigma P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1)

/-- Explicit equilibrium `y2(y1) = (AA / aA) sigma_SS(C4 y1)`. -/
noncomputable def eqY2 (P : LaNMMParams) (y1 : ℝ) : ℝ :=
  (P.AA / P.aA) * sigma P.phi0 P.r P.v0 (P.C4 * y1)

/-- Explicit equilibrium `y3(y1) = (AGs / aGs) sigma_SST(C5 y1)`. -/
noncomputable def eqY3 (P : LaNMMParams) (y1 : ℝ) : ℝ :=
  (P.AGs / P.aGs) * sigma P.phi0 P.r P.v0 (P.C5 * y1)

/-- Explicit external input parameterization `Phi1(y1, y4)` (in mV, entering `C3 * phie1`). -/
noncomputable def eqPhi1 (P : LaNMMParams) (y1 y4 : ℝ) : ℝ :=
  (invExcitatory P.AA P.aA P.phi0 P.r P.v0 y1 -
    (P.C1 * eqY2 P y1 + P.C2 * eqY3 P y1 + P.C11 * y4)) / P.C3

/-- Explicit external input parameterization `Phi2(y1, y4, y5)` (in mV, entering `C8 * phie2`). -/
noncomputable def eqPhi2 (P : LaNMMParams) (y1 y4 y5 : ℝ) : ℝ :=
  (invExcitatory P.AA P.aA P.phi0 P.r P.v0P2 y4 -
    (P.C6 * y4 + P.C7 * y5 + P.C12 * y1)) / P.C8

/-- Five-population equilibrium slope vector `(s1, s2, s3, s4, s5)` for `(P1, SS, SST, P2, PV)`. -/
structure SlopeVec where
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ
  s4 : ℝ
  s5 : ℝ

/-- Positivity of all five equilibrium sigmoid derivatives. -/
def SlopeVec.Pos (S : SlopeVec) : Prop :=
  0 < S.s1 ∧ 0 < S.s2 ∧ 0 < S.s3 ∧ 0 < S.s4 ∧ 0 < S.s5

/-- Diagonal synaptic rate matrix `D = diag(aA, aA, aGs, aA, aGf)` on `Fin 5`. -/
def rateDiag (P : LaNMMParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![P.aA, P.aA, P.aGs, P.aA, P.aGf]

/-- Verbatim Eq. (5j) damping diagonal `D_verb = diag(aA, aA, aGs, aA, 0)` (missing PV damping). -/
def rateDiagVerb (P : LaNMMParams) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal ![P.aA, P.aA, P.aGs, P.aA, 0]

/-- Lower-left 5x5 stiffness-minus-coupling matrix `M = D^2 - K` of the corrected LaNMM Jacobian. -/
def stiffMatrix (P : LaNMMParams) (S : SlopeVec) : Matrix (Fin 5) (Fin 5) ℝ :=
  let g1 := P.aA * P.AA * S.s1
  let g2 := P.aA * P.AA * S.s2
  let g3 := P.aGs * P.AGs * S.s3
  let g4 := P.aA * P.AA * S.s4
  let g5 := P.aGf * P.AGf * S.s5
  !![P.aA ^ 2,       -g1 * P.C1, -g1 * P.C2, -g1 * P.C11,           0;
     -g2 * P.C4,     P.aA ^ 2,   0,          0,                     0;
     -g3 * P.C5,     0,          P.aGs ^ 2,  0,                     0;
     -g4 * P.C12,    0,          0,          P.aA ^ 2 - g4 * P.C6,  -g4 * P.C7;
     -g5 * P.C13,    0,          0,          -g5 * P.C9,            P.aGf ^ 2 - g5 * P.C10]

/-- Full 10x10 Jacobian matrix `J10` of the corrected Eq. (5a)-(5j) LaNMM in block coordinates
    `(y1..y5) ⊕ (y6..y10)`. -/
def jacobian10D (P : LaNMMParams) (S : SlopeVec) : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  Matrix.fromBlocks 0 (1 : Matrix (Fin 5) (Fin 5) ℝ) (-stiffMatrix P S) (-((2 : ℝ) • rateDiag P))

/-- Full 10x10 Jacobian matrix `J10_verb` of verbatim Eq. (5a)-(5j) where Eq. (5j) is solved
    explicitly as `y10_dot = (1 + 2 aGf)^(-1) (aGf AGf sigma_PV(...) - aGf^2 y5)`. -/
noncomputable def jacobian10DVerbatim (P : LaNMMParams) (S : SlopeVec) :
    Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ :=
  let g1 := P.aA * P.AA * S.s1
  let g2 := P.aA * P.AA * S.s2
  let g3 := P.aGs * P.AGs * S.s3
  let g4 := P.aA * P.AA * S.s4
  let g5 := P.aGf * P.AGf * S.s5
  let d := 1 + 2 * P.aGf
  let Mv : Matrix (Fin 5) (Fin 5) ℝ :=
    !![P.aA ^ 2,        -g1 * P.C1, -g1 * P.C2, -g1 * P.C11,           0;
       -g2 * P.C4,      P.aA ^ 2,   0,          0,                     0;
       -g3 * P.C5,      0,          P.aGs ^ 2,  0,                     0;
       -g4 * P.C12,     0,          0,          P.aA ^ 2 - g4 * P.C6,  -g4 * P.C7;
       -g5 * P.C13 / d, 0,          0,          -g5 * P.C9 / d,        (P.aGf ^ 2 - g5 * P.C10) / d]
  Matrix.fromBlocks 0 (1 : Matrix (Fin 5) (Fin 5) ℝ) (-Mv) (-((2 : ℝ) • rateDiagVerb P))

/-- Deep-layer 6D Jansen-Rit characteristic polynomial factor `D_JR(lam)`. -/
def deepJRChar (P : LaNMMParams) (S : SlopeVec) (lam : ℝ) : ℝ :=
  let pA := (lam + P.aA) ^ 2
  let ps := (lam + P.aGs) ^ 2
  let g1 := P.aA * P.AA * S.s1
  let g2 := P.aA * P.AA * S.s2
  let g3 := P.aGs * P.AGs * S.s3
  pA ^ 2 * ps - g1 * (P.C1 * P.C4 * g2 * ps + P.C2 * P.C5 * g3 * pA)

/-- Superficial-layer 4D PING characteristic polynomial factor `D_PING(lam)`. -/
def superficialPINGChar (P : LaNMMParams) (S : SlopeVec) (lam : ℝ) : ℝ :=
  let pA := (lam + P.aA) ^ 2
  let pf := (lam + P.aGf) ^ 2
  let g4 := P.aA * P.AA * S.s4
  let g5 := P.aGf * P.AGf * S.s5
  (pA - g4 * P.C6) * (pf - g5 * P.C10) - g4 * g5 * P.C7 * P.C9

/-- Cross-laminar coupling determinant correction connecting deep JR (`P1`) and
    superficial PING (`P2, PV`). -/
def crossLaminarTerm (P : LaNMMParams) (S : SlopeVec) (lam : ℝ) : ℝ :=
  let pA := (lam + P.aA) ^ 2
  let ps := (lam + P.aGs) ^ 2
  let pf := (lam + P.aGf) ^ 2
  let g1 := P.aA * P.AA * S.s1
  let g4 := P.aA * P.AA * S.s4
  let g5 := P.aGf * P.AGf * S.s5
  pA * ps * g1 * P.C11 * g4 * (P.C12 * (pf - g5 * P.C10) + P.C7 * P.C13 * g5)

/-- Formal degree-10 real polynomial `P10(X)` equal to `det(X I_10 - J10)`. -/
noncomputable def laNMMCharPoly (P : LaNMMParams) (S : SlopeVec) : Polynomial ℝ :=
  let pA : Polynomial ℝ := (X + C P.aA) ^ 2
  let ps : Polynomial ℝ := (X + C P.aGs) ^ 2
  let pf : Polynomial ℝ := (X + C P.aGf) ^ 2
  let g1 := P.aA * P.AA * S.s1
  let g2 := P.aA * P.AA * S.s2
  let g3 := P.aGs * P.AGs * S.s3
  let g4 := P.aA * P.AA * S.s4
  let g5 := P.aGf * P.AGf * S.s5
  let dJR := pA ^ 2 * ps - C g1 * (C (P.C1 * P.C4 * g2) * ps + C (P.C2 * P.C5 * g3) * pA)
  let dPING := (pA - C (g4 * P.C6)) * (pf - C (g5 * P.C10)) - C (g4 * g5 * P.C7 * P.C9)
  let cross := pA * ps * C (g1 * P.C11 * g4) *
    (C P.C12 * (pf - C (g5 * P.C10)) + C (P.C7 * P.C13 * g5))
  dJR * dPING - cross

/-- PV self-inhibition denominator `Delta_PV = 1 - (AGf / aGf) C10 s5 >= 1`. -/
noncomputable def deltaPV (P : LaNMMParams) (s5 : ℝ) : ℝ :=
  1 - (P.AGf / P.aGf) * P.C10 * s5

/-- Determinant `det(DPhi(y1, y4))` of the 2x2 Jacobian of the equilibrium input map
    `(y1, y4) ↦ (Phi1, Phi2)` at slope vector `S`. -/
noncomputable def eqMapJacDet (P : LaNMMParams) (S : SlopeVec) : ℝ :=
  let dPV := deltaPV P S.s5
  let dPhi1_dy1 := (P.aA / (P.AA * S.s1) - P.C1 * (P.AA / P.aA) * P.C4 * S.s2 -
    P.C2 * (P.AGs / P.aGs) * P.C5 * S.s3) / P.C3
  let dPhi1_dy4 := -P.C11 / P.C3
  let dy5_dy1 := ((P.AGf / P.aGf) * P.C13 * S.s5) / dPV
  let dy5_dy4 := ((P.AGf / P.aGf) * P.C9 * S.s5) / dPV
  let dPhi2_dy1 := (-P.C12 - P.C7 * dy5_dy1) / P.C8
  let dPhi2_dy4 := (P.aA / (P.AA * S.s4) - P.C6 - P.C7 * dy5_dy4) / P.C8
  dPhi1_dy1 * dPhi2_dy4 - dPhi1_dy4 * dPhi2_dy1

/-- Monic real quartic evaluated on `ℂ`: `z^4 + c3 z^3 + c2 z^2 + c1 z + c0`. -/
def quarticEvalC (c3 c2 c1 c0 : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + (c3 : ℂ) * z ^ 3 + (c2 : ℂ) * z ^ 2 + (c1 : ℂ) * z + (c0 : ℂ)

/-- Third Routh-Hurwitz determinant `H3 = c3 c2 c1 - c1^2 - c3^2 c0` of a monic quartic. -/
def quarticH3 (c3 c2 c1 c0 : ℝ) : ℝ :=
  c3 * c2 * c1 - c1 ^ 2 - c3 ^ 2 * c0

/-- Effective 4D PING gains `(alpha, beta, gamma_c)` with all three nonnegative
    (`AGf < 0`, so `-AGf = |AGf| > 0`). -/
def pingAlpha (P : LaNMMParams) (s4 : ℝ) : ℝ := P.aA * P.AA * P.C6 * s4
def pingBeta (P : LaNMMParams) (s5 : ℝ) : ℝ := P.aGf * (-P.AGf) * P.C10 * s5
def pingGamma (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  P.aA * P.AA * P.aGf * (-P.AGf) * P.C7 * P.C9 * s4 * s5

/-- Corrected 4D PING monic quartic coefficients `(c3, c2, c1, c0)`. -/
def pingC3 (P : LaNMMParams) : ℝ := 2 * (P.aA + P.aGf)
def pingC2 (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  P.aA ^ 2 + 4 * P.aA * P.aGf + P.aGf ^ 2 - pingAlpha P s4 + pingBeta P s5
def pingC1 (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  2 * (P.aA ^ 2 * P.aGf + P.aA * P.aGf ^ 2 + P.aA * pingBeta P s5 - P.aGf * pingAlpha P s4)
def pingC0 (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  (P.aA ^ 2 - pingAlpha P s4) * (P.aGf ^ 2 + pingBeta P s5) + pingGamma P s4 s5

/-- Verbatim Eq. (5j) 4D PING monic quartic coefficients `(c3_v, c2_v, c1_v, c0_v)`. -/
noncomputable def pingVerbC3 (P : LaNMMParams) : ℝ := 2 * P.aA
noncomputable def pingVerbC2 (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  (P.aA ^ 2 - pingAlpha P s4) + (P.aGf ^ 2 + pingBeta P s5) / (1 + 2 * P.aGf)
noncomputable def pingVerbC1 (P : LaNMMParams) (s5 : ℝ) : ℝ :=
  2 * P.aA * (P.aGf ^ 2 + pingBeta P s5) / (1 + 2 * P.aGf)
noncomputable def pingVerbC0 (P : LaNMMParams) (s4 s5 : ℝ) : ℝ :=
  ((P.aA ^ 2 - pingAlpha P s4) * (P.aGf ^ 2 + pingBeta P s5) + pingGamma P s4 s5) /
    (1 + 2 * P.aGf)

/-- Exact analytical Alzheimer's PV-dysfunction gamma-Hopf extinction threshold
    `C7_extinct = 8 a_Gf C10 / (phi0 r A_A C9)`. -/
noncomputable def pingC7Extinct (P : LaNMMParams) : ℝ :=
  8 * P.aGf * P.C10 / (P.phi0 * P.r * P.AA * P.C9)

/-- Complex evaluation of the 4D PING polynomial `D_PING(z)`. -/
def pingCharC (P : LaNMMParams) (s4 s5 : ℝ) (z : ℂ) : ℂ :=
  quarticEvalC (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) z

/-- Complex evaluation of the verbatim Eq. (5j) 4D PING polynomial `D_PING_verb(z)`. -/
noncomputable def pingVerbCharC (P : LaNMMParams) (s4 s5 : ℝ) (z : ℂ) : ℂ :=
  quarticEvalC (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) z

/-- Complex evaluation of the deep 6D Jansen-Rit polynomial `D_JR(z)`. -/
def deepJRCharC (P : LaNMMParams) (s1 s2 s3 : ℝ) (z : ℂ) : ℂ :=
  let pA := (z + (P.aA : ℂ)) ^ 2
  let ps := (z + (P.aGs : ℂ)) ^ 2
  let g1 : ℂ := ((P.aA * P.AA * s1 : ℝ) : ℂ)
  let g2 : ℂ := ((P.aA * P.AA * s2 : ℝ) : ℂ)
  let g3 : ℂ := ((P.aGs * P.AGs * s3 : ℝ) : ℂ)
  pA ^ 2 * ps - g1 * (((P.C1 * P.C4 : ℝ) : ℂ) * g2 * ps + ((P.C2 * P.C5 : ℝ) : ℂ) * g3 * pA)

/-! ### Theorem 1: Synaptic Alpha-Kernel, Laminar Filter Ordering & Sigmoid-Slope Audit -/

/-- Theorem 1 (`Eqs. (1)-(4), Fig. 2, Table 1`):
    (1) Exact Green-function ODE `(d^2/dt^2 + 2 a d/dt + a^2) h(t) = 0`, impulse values
        `h(0) = 0`, `h'(0) = A a`, peak value `h(1/a) = A / e`, strict unimodality on
        `[0, 1/a]` and `[1/a, ∞)`, and exact total impulse integral (DC gain) `A / a`;
    (2) Exact Fourier transfer magnitude `‖H(j omega)‖ = |A| a / (a^2 + omega^2)`,
        strict low-pass decay on `[0, ∞)`, and exact half-power cutoff
        `omega_{-3dB}^2 = (sqrt 2 - 1) a^2`;
    (3) Exact Table 1 laminar frequency-bias ordering (Fig. 2b): AMPA is strictly
        weakest at all frequencies, and fast GABA (`G_f`) exceeds slow GABA (`G_s`)
        iff `omega^2 > 6680` (`f > 13.008 Hz`);
    (4) Exact Eq. (3) sigmoid range `(0, 2 phi0)`, derivative formula, unique slope
        maximum `sigma'(v0) = phi0 * r / 2`, and verbatim Table 1 audit showing
        `sigma'(v0) = r ↔ phi0 = 2`, hence `sigma'(v0) = 7/10 ≠ 14/25 = r` on Table 1. -/
def StatementSynapticKernelFilterAndSigmoidSlope : Prop :=
  (∀ (A a : ℝ), 0 < a →
    (∀ t : ℝ,
      HasDerivAt (alphaKernel A a) (alphaKernelDeriv A a t) t ∧
      HasDerivAt (alphaKernelDeriv A a) (alphaKernelDeriv2 A a t) t ∧
      alphaKernelDeriv2 A a t + 2 * a * alphaKernelDeriv A a t + a ^ 2 * alphaKernel A a t = 0 ∧
      HasDerivAt (alphaKernelAntideriv A a) (alphaKernel A a t) t) ∧
    alphaKernel A a 0 = 0 ∧
    alphaKernelDeriv A a 0 = A * a ∧
    alphaKernel A a (1 / a) = A / Real.exp 1 ∧
    alphaKernelAntideriv A a 0 = -(A / a) ∧
    Filter.Tendsto (alphaKernelAntideriv A a) Filter.atTop (nhds 0) ∧
    (0 < A →
      StrictMonoOn (alphaKernel A a) (Set.Icc 0 (1 / a)) ∧
      StrictAntiOn (alphaKernel A a) (Set.Ici (1 / a)) ∧
      ∀ t : ℝ, 0 ≤ t → alphaKernel A a t ≤ A / Real.exp 1)) ∧
  (∀ (A a omega : ℝ), 0 < a →
    ‖freqResponse A a omega‖ = freqResponseMag A a omega ∧
    (A ≠ 0 →
      StrictAntiOn (freqResponseMag A a) (Set.Ici 0) ∧
      (freqResponseMag A a omega ^ 2 = (freqResponseMag A a 0) ^ 2 / 2 ↔
        omega ^ 2 = (Real.sqrt 2 - 1) * a ^ 2))) ∧
  (let P := table1LaNMM
   ∀ omega : ℝ,
    freqResponseMag P.AA P.aA omega < freqResponseMag P.AGs P.aGs omega ∧
    freqResponseMag P.AA P.aA omega < freqResponseMag P.AGf P.aGf omega ∧
    (freqResponseMag P.AGf P.aGf omega > freqResponseMag P.AGs P.aGs omega ↔
      omega ^ 2 > 6680) ∧
    (freqResponseMag P.AGs P.aGs omega > freqResponseMag P.AGf P.aGf omega ↔
      omega ^ 2 < 6680)) ∧
  (∀ (phi0 r v0 v : ℝ), 0 < phi0 → 0 < r →
    0 < sigma phi0 r v0 v ∧
    sigma phi0 r v0 v < 2 * phi0 ∧
    sigma phi0 r v0 v0 = phi0 ∧
    HasDerivAt (sigma phi0 r v0) (sigmaDeriv phi0 r v0 v) v ∧
    0 < sigmaDeriv phi0 r v0 v ∧
    sigmaDeriv phi0 r v0 v ≤ phi0 * r / 2 ∧
    sigmaDeriv phi0 r v0 v0 = phi0 * r / 2 ∧
    (sigmaDeriv phi0 r v0 v0 = r ↔ phi0 = 2)) ∧
  (let P := table1LaNMM
   sigmaDeriv P.phi0 P.r P.v0 P.v0 = 7 / 10 ∧
   sigmaDeriv P.phi0 P.r P.v0 P.v0 ≠ P.r)

/-! ### Theorem 2: 10D Equilibrium Reduction, Global PV Uniqueness & Input-Scaling Audit -/

/-- Theorem 2 (`Eqs. (5a)-(5j), Table 1, Sects. 3.1-3.2`):
    (1) Global existence, uniqueness, strict negativity bounds, and strict antitonicity
        in `(y1, y4)` of the PV equilibrium root `y5*(y1, y4)` for all valid parameters;
    (2) Exact iff-equivalence between 10D LaNMM equilibria and the 2D equilibrium surface
        `(y1, y4) ∈ (0, Y_max)^2` with explicit inputs `(Phi1(y1, y4), Phi2(y1, y4, y5*))`;
    (3) Verbatim Table 1 external-input scaling audit: substituting unscaled `phie1 >= 107`
        directly into Eq. (5b) with `C3 = 1` forces `v1 > 32 mV` at EVERY equilibrium,
        driving `sigma'_{P1}(v1) < 10^-5` and forcing `D_JR(0) > a_A^4 a_Gs^2 / 2 > 0`,
        whereas Table 1 scales firing-rate inputs `p1` (Hz) by `AA / aA = 13/400` mV/Hz. -/
def StatementEquilibriumReductionAndInputScalingAudit : Prop :=
  (∀ (P : LaNMMParams), P.Valid →
    (∀ y1 y4 : ℝ,
      ∃! y5 : ℝ, pvEqResidual P y1 y4 y5 = 0 ∧
        2 * P.phi0 * P.AGf / P.aGf < y5 ∧ y5 < 0) ∧
    (∀ y1 y4 y5 y1' y4' y5' : ℝ,
      pvEqResidual P y1 y4 y5 = 0 →
      pvEqResidual P y1' y4' y5' = 0 →
      y1 ≤ y1' → y4 ≤ y4' → (y1 < y1' ∧ 0 < P.C13 ∨ y4 < y4') →
      y5' < y5)) ∧
  (∀ (P : LaNMMParams) (phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ),
    P.Valid →
    (IsLaNMMEquilibrium P phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 ↔
      y6 = 0 ∧ y7 = 0 ∧ y8 = 0 ∧ y9 = 0 ∧ y10 = 0 ∧
      0 < y1 ∧ y1 < yExcitMax P ∧
      0 < y4 ∧ y4 < yExcitMax P ∧
      y2 = eqY2 P y1 ∧
      y3 = eqY3 P y1 ∧
      pvEqResidual P y1 y4 y5 = 0 ∧
      phie1 = eqPhi1 P y1 y4 ∧
      phie2 = eqPhi2 P y1 y4 y5)) ∧
  (let P := table1LaNMM
   yExcitMax P = 13 / 80 ∧
   P.AA / P.aA = 13 / 400 ∧
   ∀ (phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 : ℝ),
    107 ≤ phie1 →
    IsLaNMMEquilibrium P phie1 phie2 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 →
    let v1 := P.C1 * y2 + P.C2 * y3 + P.C3 * phie1 + P.C11 * y4
    let S : SlopeVec :=
      { s1 := sigmaDeriv P.phi0 P.r P.v0 v1,
        s2 := sigmaDeriv P.phi0 P.r P.v0 (P.C4 * y1),
        s3 := sigmaDeriv P.phi0 P.r P.v0 (P.C5 * y1),
        s4 := sigmaDeriv P.phi0 P.r P.v0P2 (P.C6 * y4 + P.C7 * y5 + P.C8 * phie2 + P.C12 * y1),
        s5 := sigmaDeriv P.phi0 P.r P.v0 (P.C9 * y4 + P.C10 * y5 + P.C13 * y1) }
    32 < v1 ∧
    S.s1 < (1 : ℝ) / 100000 ∧
    P.aA ^ 4 * P.aGs ^ 2 / 2 < deepJRChar P S 0)

/-! ### Theorem 3: 10D Jacobian Factorization, Saddle-Node Identity & Sect. 3.2 Spectrum Audit -/

/-- Theorem 3 (`Eqs. (5a)-(5j), Sect. 3.2`):
    (1) Exact uniform 10D divergence `tr(J10) = -(6 aA + 2 aGs + 2 aGf)` (`-1140` on Table 1);
    (2) Exact 10D characteristic-polynomial identity
        `det(lam I - J10) = D_JR(lam) D_PING(lam) - cross(lam) = P10.eval lam`
        with exact laminar spectral decoupling when `C11 = 0` or `C12 = C13 = 0`;
    (3) Exact 10D saddle-node Jacobian determinant identity
        `det(J10) = aA^4 AA^2 aGs^2 aGf^2 C3 C8 s1 s4 Delta_PV det(DPhi)`,
        yielding `det(J10) = 0 ↔ det(DPhi) = 0` for all valid parameters and positive slopes;
    (4) Sect. 3.2 eigenvalue-count audit: `laNMMCharPoly P S` is monic of exact degree 10,
        so any real factorization into `k` quadratic factors (complex conjugate pairs) and
        `m` linear factors (real eigenvalues) enforces `2 k + m = 10`, refuting Sect. 3.2's
        published claim of `(k, m) = (3, 2)` (`2*3 + 2 = 8 ≠ 10`). -/
def StatementJacobianFactorizationAndSpectrumAudit : Prop :=
  (∀ (P : LaNMMParams) (S : SlopeVec),
    Matrix.trace (jacobian10D P S) = -(6 * P.aA + 2 * P.aGs + 2 * P.aGf) ∧
    (∀ lam : ℝ,
      ((lam • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) - jacobian10D P S).det =
        deepJRChar P S lam * superficialPINGChar P S lam - crossLaminarTerm P S lam) ∧
      (laNMMCharPoly P S).eval lam =
        deepJRChar P S lam * superficialPINGChar P S lam - crossLaminarTerm P S lam) ∧
    ((P.C11 = 0 ∨ (P.C12 = 0 ∧ P.C13 = 0)) →
      ∀ lam : ℝ,
        (lam • (1 : Matrix (Fin 5 ⊕ Fin 5) (Fin 5 ⊕ Fin 5) ℝ) - jacobian10D P S).det =
          deepJRChar P S lam * superficialPINGChar P S lam)) ∧
  (∀ (P : LaNMMParams) (S : SlopeVec),
    P.Valid → S.Pos →
    1 < deltaPV P S.s5 ∧
    (jacobian10D P S).det =
      P.aA ^ 4 * P.AA ^ 2 * P.aGs ^ 2 * P.aGf ^ 2 * P.C3 * P.C8 *
        S.s1 * S.s4 * deltaPV P S.s5 * eqMapJacDet P S ∧
    ((jacobian10D P S).det = 0 ↔ eqMapJacDet P S = 0)) ∧
  (∀ (P : LaNMMParams) (S : SlopeVec),
    (laNMMCharPoly P S).Monic ∧
    (laNMMCharPoly P S).natDegree = 10 ∧
    ∀ (k m : ℕ) (qs : Fin k → Polynomial ℝ) (ls : Fin m → Polynomial ℝ),
      (∀ i, (qs i).natDegree = 2) →
      (∀ j, (ls j).natDegree = 1) →
      laNMMCharPoly P S = (∏ i, qs i) * (∏ j, ls j) →
      2 * k + m = 10 ∧ ¬ (k = 3 ∧ m = 2)) ∧
  (Matrix.trace (jacobian10D table1LaNMM { s1 := 0, s2 := 0, s3 := 0, s4 := 0, s5 := 0 }) = -1140)

/-! ### Theorem 4: Verbatim Eq. (5j) Damping Typo & Universal PING Destabilization Audit -/

/-- Theorem 4 (`Eq. (5j)` Verbatim Erratum Audit):
    (1) Complete monic real quartic Routh-Hurwitz equivalence: every complex root of
        `z^4 + c3 z^3 + c2 z^2 + c1 z + c0` has `z.re < 0` iff `c3 > 0 ∧ c1 > 0 ∧ c0 > 0 ∧ H3 > 0`;
        moreover if `c3 > 0 ∧ c1 > 0 ∧ c0 > 0 ∧ H3 < 0`, there exists a complex root with
        strictly positive real part `z.re > 0`;
    (2) Verbatim Eq. (5j) (`-2 aGf y10_dot` instead of `-2 aGf y10`) loses PV damping:
        `tr(J10_verb) = -(6 aA + 2 aGs) = tr(J10) + 2 aGf` (`-700` vs `-1140` on Table 1),
        and `1 + 2 aGf = 441 = 21^2` on Table 1;
    (3) Isolated verbatim PV oscillator (`C9 = C13 = 0`) conserves the exact Hamiltonian
        energy `E(y5, y10)` along every solution (`dE/dt = 0`), eliminating dissipation;
    (4) Universal verbatim 4D PING destabilization: for EVERY valid parameter set with
        `C7 > 0` and EVERY positive slopes `s4, s5 > 0`,
        `H3_verb = -4 aA^2 pingGamma / (1 + 2 aGf) < 0` identically, so verbatim 4D PING
        NEVER admits a Hurwitz-stable equilibrium (`∃ z : ℂ, pingVerbCharC z = 0 ∧ 0 ≤ z.re`,
        and strictly `0 < z.re` whenever `pingVerbC0 ≠ 0`);
    (5) Direct Table 1 contrast at resting slopes `s4 = s5 = 1/100`: corrected 4D PING
        is strictly Hurwitz-stable (`∀ z, pingCharC z = 0 → z.re < 0`), whereas verbatim
        4D PING has an exponentially growing mode (`∃ z, pingVerbCharC z = 0 ∧ 0 < z.re`). -/
def StatementVerbatimEq5jDestabilizationAudit : Prop :=
  (∀ c3 c2 c1 c0 : ℝ,
    ((∀ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 → z.re < 0) ↔
      (0 < c3 ∧ 0 < c1 ∧ 0 < c0 ∧ 0 < quarticH3 c3 c2 c1 c0)) ∧
    (0 < c3 → 0 < c1 → 0 < c0 → quarticH3 c3 c2 c1 c0 < 0 →
      ∃ z : ℂ, quarticEvalC c3 c2 c1 c0 z = 0 ∧ 0 < z.re)) ∧
  (∀ (P : LaNMMParams) (S : SlopeVec),
    Matrix.trace (jacobian10DVerbatim P S) = -(6 * P.aA + 2 * P.aGs) ∧
    Matrix.trace (jacobian10DVerbatim P S) = Matrix.trace (jacobian10D P S) + 2 * P.aGf) ∧
  (∀ (P : LaNMMParams) (y5 y10 : ℝ → ℝ) (t : ℝ),
    P.Valid →
    HasDerivAt y5 (y10 t) t →
    HasDerivAt y10
      ((P.aGf * P.AGf * sigma P.phi0 P.r P.v0 (P.C10 * y5 t) - P.aGf ^ 2 * y5 t) /
        (1 + 2 * P.aGf)) t →
    let E : ℝ → ℝ := fun u =>
      (1 + 2 * P.aGf) / 2 * (y10 u) ^ 2 + P.aGf ^ 2 / 2 * (y5 u) ^ 2 -
        P.aGf * P.AGf * (2 * P.phi0 / (P.r * P.C10)) *
          Real.log (1 + Real.exp (P.r * (P.C10 * y5 u - P.v0)))
    HasDerivAt E 0 t) ∧
  (∀ (P : LaNMMParams) (s4 s5 : ℝ),
    P.Valid → 0 < P.C7 → 0 < s4 → 0 < s5 →
    quarticH3 (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) =
      -(4 * P.aA ^ 2 * pingGamma P s4 s5 / (1 + 2 * P.aGf)) ∧
    quarticH3 (pingVerbC3 P) (pingVerbC2 P s4 s5) (pingVerbC1 P s5) (pingVerbC0 P s4 s5) < 0 ∧
    (∃ z : ℂ, pingVerbCharC P s4 s5 z = 0 ∧ 0 ≤ z.re) ∧
    (pingVerbC0 P s4 s5 ≠ 0 → ∃ z : ℂ, pingVerbCharC P s4 s5 z = 0 ∧ 0 < z.re)) ∧
  (let P := table1LaNMM
   1 + 2 * P.aGf = 441 ∧
   Matrix.trace (jacobian10DVerbatim P { s1 := 0, s2 := 0, s3 := 0, s4 := 0, s5 := 0 }) = -700 ∧
   (∀ z : ℂ, pingCharC P (1 / 100) (1 / 100) z = 0 → z.re < 0) ∧
   (∃ z : ℂ, pingVerbCharC P (1 / 100) (1 / 100) z = 0 ∧ 0 < z.re))

/-! ### Theorem 5: PV Dysfunction Gamma-Extinction Threshold & Alpha-Gamma Separation -/

/-- Theorem 5 (`Sect. 3.3, Fig. 10`):
    (1) Exact sum-of-squares Hurwitz identity for the 4D PING subsystem:
        `H3 = 4 aA aGf ((aA + aGf)^2 - alpha - beta)^2 + 4 (aA + aGf)^2 aA aGf (-AGf) s5 (4 aGf C10 - AA C7 C9 s4)`;
    (2) Exact Alzheimer's PV-dysfunction gamma-extinction threshold
        `C7_extinct = 8 aGf C10 / (phi0 r AA C9)` (`17600 / 91 ≈ 193.41` for Table 1):
        - Whenever `0 ≤ C7 < C7_extinct`, `H3 > 0` strictly for ALL `(v4, v5) ∈ ℝ^2`
          and ALL external inputs, so NO Hopf bifurcation (`pingCharC (i omega) = 0`)
          can exist anywhere in the 4D PING module;
        - Exact sharpness: whenever `C7 > C7_extinct` and
          `0 < (aA + aGf)^2 - alpha_max ≤ beta_max`, there exist admissible slopes
          `s4, s5 ∈ (0, phi0 r / 2]` with `H3 < 0` (instantiated on Table 1 at
          `s4 = 7/10, s5 = 1153/8800` for any `C7 > 17600/91`, including `300` and `550`);
    (3) Complete PV loss (`C7 = 0`): `D_PING(z)` factors into real `P2` modes
        `(z + aA)^2 = alpha` (saddle-node / bistability on Table 1 since
        `aA^2 - alpha_max = -5925 < 0`, i.e., `C6 = 70 > 4000/91`) and strictly damped
        PV modes with `z.re = -aGf < 0`;
    (4) Exact PING Hopf frequency law `omega^2 = c1 / c3` (independent of `C7, C9`) with
        Table 1 global gamma band `353650 / 32 ≤ omega^2 ≤ 166375`, and deep Jansen-Rit
        SST-inhibition necessity: when `C2 * C5 = 0`, `D_JR(i omega) ≠ 0` for all `omega ∈ ℝ`,
        whereas pure `P1-SST` feedback (`C1 * C4 = 0`) has natural Hopf frequency
        `omega_JR^2 = aA aGs = 5000` (`11.25 Hz`, alpha) vs uncoupled PING `aA aGf = 22000`
        (`23.61 Hz`), ratio `aGf / aGs = 22/5`. -/
def StatementPVDysfunctionGammaExtinctionAndFrequencyBands : Prop :=
  (∀ (P : LaNMMParams) (s4 s5 : ℝ),
    quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) =
      4 * P.aA * P.aGf * ((P.aA + P.aGf) ^ 2 - pingAlpha P s4 - pingBeta P s5) ^ 2 +
        4 * (P.aA + P.aGf) ^ 2 * P.aA * P.aGf * (-P.AGf) * s5 *
          (4 * P.aGf * P.C10 - P.AA * P.C7 * P.C9 * s4)) ∧
  (∀ (P : LaNMMParams),
    P.Valid → P.C7 < pingC7Extinct P →
    ∀ (v4 v5 omega : ℝ),
      let s4 := sigmaDeriv P.phi0 P.r P.v0P2 v4
      let s5 := sigmaDeriv P.phi0 P.r P.v0 v5
      0 < quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) ∧
      (omega ≠ 0 → pingCharC P s4 s5 (Complex.I * (omega : ℂ)) ≠ 0)) ∧
  (∀ (P : LaNMMParams),
    P.Valid → pingC7Extinct P < P.C7 →
    let smax := sigmaSlopeMax P
    let alphaMax := pingAlpha P smax
    let betaMax := pingBeta P smax
    0 < (P.aA + P.aGf) ^ 2 - alphaMax →
    (P.aA + P.aGf) ^ 2 - alphaMax ≤ betaMax →
    ∃ s4 s5 : ℝ,
      0 < s4 ∧ s4 ≤ smax ∧ 0 < s5 ∧ s5 ≤ smax ∧
      quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) < 0) ∧
  (∀ (P : LaNMMParams) (s4 s5 : ℝ) (z : ℂ),
    P.Valid → P.C7 = 0 → 0 ≤ s4 → 0 ≤ s5 →
    pingCharC P s4 s5 z =
      ((z + (P.aA : ℂ)) ^ 2 - (pingAlpha P s4 : ℂ)) *
        ((z + (P.aGf : ℂ)) ^ 2 + (pingBeta P s5 : ℂ)) ∧
    (pingCharC P s4 s5 z = 0 → z.im = 0 ∨ z.re = -P.aGf)) ∧
  (∀ (P : LaNMMParams) (s4 s5 omega : ℝ),
    P.Valid →
    pingCharC P s4 s5 (Complex.I * (omega : ℂ)) = 0 →
    omega ≠ 0 →
    omega ^ 2 = pingC1 P s4 s5 / pingC3 P ∧
    quarticH3 (pingC3 P) (pingC2 P s4 s5) (pingC1 P s4 s5) (pingC0 P s4 s5) = 0) ∧
  (∀ (P : LaNMMParams) (s1 s2 s3 omega : ℝ),
    P.Valid → 0 ≤ s1 → 0 ≤ s2 → 0 ≤ s3 →
    (P.C2 * P.C5 = 0 → omega ≠ 0 → deepJRCharC P s1 s2 s3 (Complex.I * (omega : ℂ)) ≠ 0) ∧
    (P.C1 * P.C4 = 0 → omega ≠ 0 →
      (deepJRCharC P s1 s2 s3 (Complex.I * (omega : ℂ)) = 0 ↔
        omega ^ 2 = P.aA * P.aGs ∧
        P.C2 * P.C5 * P.aA * P.AA * P.aGs * (-P.AGs) * s1 * s3 =
          P.aA * P.aGs * (P.aA + P.aGs) ^ 2))) ∧
  (let P := table1LaNMM
   pingC7Extinct P = 17600 / 91 ∧
   P.aA ^ 2 - pingAlpha P (sigmaSlopeMax P) = -5925 ∧
   (∀ s4 s5 : ℝ, 0 ≤ s4 → s4 ≤ sigmaSlopeMax P → 0 ≤ s5 → s5 ≤ sigmaSlopeMax P →
     353650 / 32 ≤ pingC1 P s4 s5 / pingC3 P ∧
     pingC1 P s4 s5 / pingC3 P ≤ 166375) ∧
   P.aA * P.aGs = 5000 ∧
   P.aA * P.aGf = 22000 ∧
   (P.aA * P.aGf) / (P.aA * P.aGs) = 22 / 5)

/-- Explicit positive non-vacuity witness on exact published Table 1 parameters. -/
theorem nonvacuous :
    table1LaNMM.Valid ∧
    yExcitMax table1LaNMM = 13 / 80 ∧
    sigmaSlopeMax table1LaNMM = 7 / 10 ∧
    pingC7Extinct table1LaNMM = 17600 / 91 ∧
    (17600 / 91 : ℝ) < table1LaNMM.C7 ∧
    1 + 2 * table1LaNMM.aGf = 441 ∧
    (table1LaNMM.aA + table1LaNMM.aGf) ^ 2 - pingAlpha table1LaNMM (sigmaSlopeMax table1LaNMM) =
      86475 ∧
    86475 ≤ pingBeta table1LaNMM (sigmaSlopeMax table1LaNMM) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold table1LaNMM LaNMMParams.Valid; norm_num
  · unfold yExcitMax table1LaNMM; norm_num
  · unfold sigmaSlopeMax table1LaNMM; norm_num
  · unfold pingC7Extinct table1LaNMM; norm_num
  · unfold table1LaNMM; norm_num
  · unfold table1LaNMM; norm_num
  · unfold pingAlpha sigmaSlopeMax table1LaNMM; norm_num
  · unfold pingBeta sigmaSlopeMax table1LaNMM; norm_num

end BioProblems.LaminarNeuralMassMultifrequency
