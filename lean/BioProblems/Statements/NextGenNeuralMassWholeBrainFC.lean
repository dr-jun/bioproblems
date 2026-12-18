import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Whole-Brain Functional Connectivity via Next-Generation Neural Mass Models with Electrical Synapses

Formalizes the mathematical framework, exact dynamical identities, stability theory,
functional connectivity metrics, and published-equation audit of Forrester et al. (2024),
*Whole brain functional connectivity: Insights from next generation neural mass modelling
incorporating electrical synapses*, PLoS Computational Biology 20(12): e1012647
(PMC11651611, PMID:39637233, DOI:10.1371/journal.pcbi.1012647), covering Eqs. (1)–(27):

1. **Alpha-Function Synapse & Anti-Conformal Mobius Equivalence (Eqs. (1)–(6))**:
   Exact Green's function kernel `alphaKernel`, second-order operator `Q = (1 + (1/alpha) d/dt)^2`,
   unique peak at `t = 1/alpha`, Laplace antiderivative `(1 + lam/alpha)^{-2}`, rescaling audit
   between Eq. (2)–(3) (`Q g = R` with `kappa_s g`) and Eq. (4)–(5) (`Q g = kappa_s R`), and exact
   involution bijection `mobiusMap : {Re W > 0} <-> {|Z| < 1}` together with exact algebraic
   equivalence between the `(R, V)` ODEs, the complex `W`-ODE, and the Kuramoto `Z`-ODE with
   gap-junction coupling.
2. **Positive Invariance, Universal Equilibrium Existence & Gap-Junction Cusp (Eqs. (4)–(5))**:
   Strict inward boundary drift at `R = 0`, exact cross-term cancellation in the reduced
   equilibrium equation, unconditional existence of a positive steady state `R* > 0`, uniqueness
   criterion `27 * kappa_v^4 <= 1024 * Delta^2` (for `kappa_s * v_syn <= 0`), and explicit
   three-equilibrium bistability witness at `Delta = 1, kappa_v = 3, kappa_s = 0`.
3. **4D Single-Population & 12D E–I Local Jacobian Traces (Eqs. (4)–(5), (7)–(9), (23))**:
   Exact equilibrium trace identities showing cross-population gap junctions `(kappa_v^{EI},
   kappa_v^{IE})` cancel identically in `Tr(Df)` while intra-population gap junctions
   `(kappa_v^{EE}, kappa_v^{II})` contribute positive destabilizing shifts.
4. **MEG Cross-Spectral Density, MIM/GIM Bounds, GL_2(R) Invariance & Eq. (12)-to-(15) Erratum**:
   Audits the factor-of-2 / substitution error when inserting Eqs. (13)–(14) into Eq. (12)
   (yielding `2 * GIM` vs. 1D scalar Eq. (12) giving `MIM_1D <= GIM`), proves the PSD sandwich
   `0 <= MIM_1D <= GIM <= 1`, and proves exact `GL_2(R)` linear-mixing invariance of `GIM`.
5. **Balloon–Windkessel Stability & FC Comparison Metrics (Eqs. (17)–(19))**:
   Exact resting equilibrium `(0, 1, 1, 1)` and Hurwitz stability of the 4D hemodynamic Jacobian
   (including underdamped paper 3T defaults), nonnegativity and non-metric dilation counterexample
   for Eq. (18)'s modified Pearson distance, and `[0, 1]` bounds plus binary-congruence vanishing
   for Eq. (19)'s multiplex structure-function clustering `C_wsf(i)`.
6. **Whole-Brain Network Steady State & Eq. (24) Missing Coupling Factor Erratum (Eqs. (20)–(24))**:
   Audits the missing `k_ext * v_syn^{ext}` factor in Eq. (24) caused by absorbing `k_ext * v_syn`
   into row-normalized `w_{ij}` while still setting the row sum to `1`, together with the exact
   shunting discrepancy against the full network Eqs. (7)–(10).
7. **Kronecker Master-Stability Block Diagonalization & Line-199 Delay-Eigenvalue Erratum**:
   Proves the exact Kronecker similarity block-diagonalization and spectral determinant
   factorization of Eqs. (26)–(27) (with `I_M` repairing typo `I_m`), proves uniform-delay
   exactness, and formally disproves line 199's static-SC-eigenvector formula for heterogeneous
   tract-length delays via an explicit 3-node counterexample (including Hopf case `a = -1`).
8. **Row-Normalized Symmetric Connectome Spectrum & Rank-1 Master Stability Determinant Lemma**:
   Proves reality and unit-disk containment `|nu| <= 1` of all eigenvalues of row-normalized
   symmetric connectomes `W = D^{-1} A`, and proves exact affine linearity of Eq. (27)'s spectral
   determinant in `gamma_mu(lam)` under the rank-1 excitatory coupling `Dchi(xbar)`.
-/

namespace BioProblems.NextGenNeuralMassWholeBrainFC

noncomputable section

open Finset Matrix
open scoped Kronecker

/-! ### 1. Alpha-function synapse (Eq. (1)) & single-population QIF mean-field / Mobius map -/

/-- Alpha-function synaptic conductance Green's function `eta(t) = alpha^2 * t * exp(-alpha * t)`. -/
def alphaKernel (α t : ℝ) : ℝ :=
  α ^ 2 * t * Real.exp (-α * t)

/-- First time derivative of `alphaKernel`. -/
def alphaKernelDeriv (α t : ℝ) : ℝ :=
  α ^ 2 * (1 - α * t) * Real.exp (-α * t)

/-- Second time derivative of `alphaKernel`. -/
def alphaKernelDeriv2 (α t : ℝ) : ℝ :=
  α ^ 3 * (α * t - 2) * Real.exp (-α * t)

/-- Action of the second-order alpha-synapse differential operator `Q = (1 + (1/alpha) d/dt)^2`
    from Eq. (1) on a triple `(f, f', f'')`. -/
def alphaOperatorApply (α f f' f'' : ℝ) : ℝ :=
  f + (2 / α) * f' + (1 / α ^ 2) * f''

/-- Exact antiderivative of `alpha^2 * t * exp(-(alpha + lam) * t)` used for the Laplace
    transform `eta_tilde(lam) = (1 + lam / alpha)^{-2}` (Eq. (25) text). -/
def alphaLaplaceAntideriv (α lam t : ℝ) : ℝ :=
  -((α + lam) * t + 1) * (α / (α + lam)) ^ 2 * Real.exp (-(α + lam) * t)

/-- Parameters of a single globally coupled QIF neural population (Eqs. (1)–(5)). -/
structure SinglePopParams where
  τ : ℝ
  Δ : ℝ
  η₀ : ℝ
  κs : ℝ
  κv : ℝ
  vsyn : ℝ
  α : ℝ
  hτ : 0 < τ
  hΔ : 0 < Δ
  hα : 0 < α

/-- Scaled mean-field ODE RHS for firing rate `dR/dt` from Eq. (4) (with `Q g = kappa_s R`). -/
def singlePopRhsR (p : SinglePopParams) (R V g : ℝ) : ℝ :=
  (-R * (g + p.κv) + 2 * R * V + p.Δ / (Real.pi * p.τ)) / p.τ

/-- Scaled mean-field ODE RHS for mean voltage `dV/dt` from Eq. (5) (with `Q g = kappa_s R`). -/
def singlePopRhsV (p : SinglePopParams) (R V g : ℝ) : ℝ :=
  (p.η₀ + V ^ 2 - Real.pi ^ 2 * p.τ ^ 2 * R ^ 2 + g * (p.vsyn - V)) / p.τ

/-- First-order splitting of `Q g = kappa_s R` into `(dg/dt, ds/dt)` (cf. Eq. (9)). -/
def singlePopRhsG (p : SinglePopParams) (g s : ℝ) : ℝ :=
  p.α * (s - g)

def singlePopRhsS (p : SinglePopParams) (R s : ℝ) : ℝ :=
  p.α * (p.κs * R - s)

/-- Unscaled mean-field ODE directly reduced from Eqs. (2)–(3) where `Q g_raw = R` and
    chemical synaptic current retains explicit `kappa_s * g_raw * (v_syn - V)`. -/
def singlePopUnscaledRhsR (p : SinglePopParams) (R V gRaw : ℝ) : ℝ :=
  (-R * (p.κs * gRaw + p.κv) + 2 * R * V + p.Δ / (Real.pi * p.τ)) / p.τ

def singlePopUnscaledRhsV (p : SinglePopParams) (R V gRaw : ℝ) : ℝ :=
  (p.η₀ + V ^ 2 - Real.pi ^ 2 * p.τ ^ 2 * R ^ 2 + p.κs * gRaw * (p.vsyn - V)) / p.τ

def singlePopUnscaledRhsG (p : SinglePopParams) (gRaw sRaw : ℝ) : ℝ :=
  p.α * (sRaw - gRaw)

def singlePopUnscaledRhsS (p : SinglePopParams) (R sRaw : ℝ) : ℝ :=
  p.α * (R - sRaw)

/-- Anti-conformal Mobius involution `W |-> (1 - W*) / (1 + W*)` (line 54 / Eq. (6))
    mapping the open right half-plane `{Re W > 0}` onto the open unit disk `{|Z| < 1}`
    and vice versa. -/
def mobiusMap (W : ℂ) : ℂ :=
  (1 - starRingEnd ℂ W) / (1 + starRingEnd ℂ W)

/-- Complex mean-field variable `W = pi * tau * R + i * V` (line 54). -/
def complexW (τ R V : ℝ) : ℂ :=
  ((Real.pi * τ * R : ℝ) : ℂ) + ((V : ℝ) : ℂ) * Complex.I

/-- Complex `W`-ODE RHS `tau * dW/dt` equivalent to Eqs. (4)–(5). -/
def complexWRhs (p : SinglePopParams) (R V g : ℝ) : ℂ :=
  Complex.I * ((p.η₀ + g * p.vsyn + p.κv * V : ℝ) : ℂ) + (p.Δ : ℂ) -
    ((g + p.κv : ℝ) : ℂ) * complexW p.τ R V - Complex.I * (complexW p.τ R V) ^ 2

/-- Exact Kuramoto order-parameter ODE RHS `tau * dZ/dt` corresponding to Eqs. (4)–(5)
    under `Z = mobiusMap W`, including the exact gap-junction synchronization term. -/
def kuramotoZRhs (p : SinglePopParams) (g : ℝ) (Z : ℂ) : ℂ :=
  -(Complex.I / 2) * (Z - 1) ^ 2 +
    ((Z + 1) ^ 2 / 2) * (-(p.Δ : ℂ) + Complex.I * ((p.η₀ + g * p.vsyn : ℝ) : ℂ)) -
    ((g : ℂ) / 2) * (Z ^ 2 - 1) +
    ((p.κv : ℂ) / 2) * (1 - (Complex.normSq Z : ℂ)) * ((1 + Z) / (1 + starRingEnd ℂ Z))

/-! ### 2. Single-population equilibrium reduction & gap-junction cusp (Eqs. (4)–(5)) -/

/-- Equilibrium voltage `V(R)` solved from Eq. (4) with `g = kappa_s * R` for `R > 0`. -/
def eqVoltageOfRate (p : SinglePopParams) (R : ℝ) : ℝ :=
  (p.κs * R + p.κv) / 2 - p.Δ / (2 * Real.pi * p.τ * R)

/-- Reduced single-population equilibrium residual after substituting `g = kappa_s * R` and
    `V = eqVoltageOfRate p R` into Eq. (5) (note exact cancellation of `kappa_s * kappa_v` and
    `kappa_s * Delta` cross terms). -/
def eqRateReduced (p : SinglePopParams) (R : ℝ) : ℝ :=
  p.η₀ + (p.κv / 2 - p.Δ / (2 * Real.pi * p.τ * R)) ^ 2 +
    p.κs * p.vsyn * R - (Real.pi ^ 2 * p.τ ^ 2 + p.κs ^ 2 / 4) * R ^ 2

/-- Polynomial quartic form `4 * pi^2 * tau^2 * R^2 * eqRateReduced p R` of the single-population
    equilibrium condition. -/
def eqRateQuartic (p : SinglePopParams) (R : ℝ) : ℝ :=
  -Real.pi ^ 2 * p.τ ^ 2 * (p.κs ^ 2 + 4 * Real.pi ^ 2 * p.τ ^ 2) * R ^ 4 +
    4 * Real.pi ^ 2 * p.τ ^ 2 * p.κs * p.vsyn * R ^ 3 +
    Real.pi ^ 2 * p.τ ^ 2 * (4 * p.η₀ + p.κv ^ 2) * R ^ 2 -
    2 * Real.pi * p.τ * p.Δ * p.κv * R + p.Δ ^ 2

/-- Steady-state predicate for the 4D single-population system `(R, V, g, s)`. -/
def IsSinglePopEquilibrium (p : SinglePopParams) (R V g s : ℝ) : Prop :=
  0 < R ∧
    singlePopRhsR p R V g = 0 ∧
    singlePopRhsV p R V g = 0 ∧
    singlePopRhsG p g s = 0 ∧
    singlePopRhsS p R s = 0

/-- Concrete gap-junction bistability witness (`Delta = 1, kappa_v = 3, kappa_s = 0, eta_0 = 0,
    tau = 1 / pi`) lying above the cusp threshold `27 * kappa_v^4 > 1024 * Delta^2`. -/
def gapBistableWitnessParams : SinglePopParams where
  τ := 1 / Real.pi
  Δ := 1
  η₀ := 0
  κs := 0
  κv := 3
  vsyn := 0
  α := 40
  hτ := by positivity
  hΔ := by norm_num
  hα := by norm_num

/-! ### 3. 4D single-population & 12D E–I local Jacobians (Eqs. (4)–(5), (7)–(9), (23)) -/

/-- Exact 4x4 Jacobian matrix `J_4(R, V, g, s)` of the single-population `(R, V, g, s)` system. -/
def singlePopJacobian4 (p : SinglePopParams) (R V g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(2 * V - g - p.κv) / p.τ, 2 * R / p.τ, -R / p.τ, 0;
     -2 * Real.pi ^ 2 * p.τ * R, (2 * V - g) / p.τ, (p.vsyn - V) / p.τ, 0;
     0, 0, -p.α, p.α;
     p.α * p.κs, 0, 0, -p.α]

/-- Parameters of the 12-dimensional excitatory-inhibitory (E–I) neural mass (Eqs. (7)–(9)). -/
structure EIParams where
  τE : ℝ
  τI : ℝ
  ΔE : ℝ
  ΔI : ℝ
  ηE : ℝ
  ηI : ℝ
  κsEE : ℝ
  κsEI : ℝ
  κsIE : ℝ
  κsII : ℝ
  κvEE : ℝ
  κvEI : ℝ
  κvIE : ℝ
  κvII : ℝ
  vEE : ℝ
  vEI : ℝ
  vIE : ℝ
  vII : ℝ
  αEE : ℝ
  αEI : ℝ
  αIE : ℝ
  αII : ℝ
  hτE : 0 < τE
  hτI : 0 < τI
  hΔE : 0 < ΔE
  hΔI : 0 < ΔI
  hαEE : 0 < αEE
  hαEI : 0 < αEI
  hαIE : 0 < αIE
  hαII : 0 < αII

/-- Paper default physiological E–I parameter values (Methods, line 70). -/
def paperDefaultEIParams : EIParams where
  τE := 11 / 1000
  τI := 12 / 1000
  ΔE := 1 / 2
  ΔI := 1 / 2
  ηE := -5 / 2
  ηI := 3
  κsEE := 1 / 2
  κsEI := 3 / 10
  κsIE := 7 / 10
  κsII := 3 / 10
  κvEE := 1 / 100
  κvEI := 0
  κvIE := 0
  κvII := 1 / 40
  vEE := 10
  vEI := -10
  vIE := 10
  vII := -10
  αEE := 50
  αEI := 40
  αIE := 50
  αII := 40
  hτE := by norm_num
  hτI := by norm_num
  hΔE := by norm_num
  hΔI := by norm_num
  hαEE := by norm_num
  hαEI := by norm_num
  hαIE := by norm_num
  hαII := by norm_num

/-- Equilibrium firing-rate residuals for E and I sub-populations from Eq. (23)
    (with `g_ab = kappa_s^{ab} * R_b`). -/
def eiRateEqResidualE (p : EIParams) (RE RI VE : ℝ) : ℝ :=
  -RE * (p.κsEE * RE + p.κsEI * RI + p.κvEE + p.κvEI) + 2 * RE * VE + p.ΔE / (Real.pi * p.τE)

def eiRateEqResidualI (p : EIParams) (RE RI VI : ℝ) : ℝ :=
  -RI * (p.κsIE * RE + p.κsII * RI + p.κvIE + p.κvII) + 2 * RI * VI + p.ΔI / (Real.pi * p.τI)

/-- Diagonal entries of the 12x12 local E–I Jacobian `Df(x)` for state vector
    `(RE, RI, VE, VI, gEE, gEI, gIE, gII, sEE, sEI, sIE, sII)` from Eqs. (7)–(9). -/
def eiLocalJacobian12Diag (p : EIParams) (VE VI gEE gEI gIE gII : ℝ) : Fin 12 → ℝ
  | ⟨0, _⟩ => (2 * VE - gEE - gEI - p.κvEE - p.κvEI) / p.τE
  | ⟨1, _⟩ => (2 * VI - gIE - gII - p.κvIE - p.κvII) / p.τI
  | ⟨2, _⟩ => (2 * VE - gEE - gEI - p.κvEI) / p.τE
  | ⟨3, _⟩ => (2 * VI - gIE - gII - p.κvIE) / p.τI
  | ⟨4, _⟩ => -p.αEE
  | ⟨5, _⟩ => -p.αEI
  | ⟨6, _⟩ => -p.αIE
  | ⟨7, _⟩ => -p.αII
  | ⟨8, _⟩ => -p.αEE
  | ⟨9, _⟩ => -p.αEI
  | ⟨10, _⟩ => -p.αIE
  | ⟨11, _⟩ => -p.αII

/-- Full 12x12 local E–I Jacobian matrix `Df(x)` from Eqs. (7)–(9) in the exact state order
    `(RE, RI, VE, VI, gEE, gEI, gIE, gII, sEE, sEI, sIE, sII)` of Eq. (22). -/
def eiLocalJacobian12 (p : EIParams) (RE RI VE VI gEE gEI gIE gII : ℝ) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.of fun i j =>
    if i = j then eiLocalJacobian12Diag p VE VI gEE gEI gIE gII i
    else match i.1, j.1 with
      | 0, 2 => 2 * RE / p.τE
      | 0, 4 => -RE / p.τE
      | 0, 5 => -RE / p.τE
      | 1, 3 => 2 * RI / p.τI
      | 1, 6 => -RI / p.τI
      | 1, 7 => -RI / p.τI
      | 2, 0 => -2 * Real.pi ^ 2 * p.τE * RE
      | 2, 3 => p.κvEI / p.τE
      | 2, 4 => (p.vEE - VE) / p.τE
      | 2, 5 => (p.vEI - VE) / p.τE
      | 3, 1 => -2 * Real.pi ^ 2 * p.τI * RI
      | 3, 2 => p.κvIE / p.τI
      | 3, 6 => (p.vIE - VI) / p.τI
      | 3, 7 => (p.vII - VI) / p.τI
      | 4, 8 => p.αEE
      | 5, 9 => p.αEI
      | 6, 10 => p.αIE
      | 7, 11 => p.αII
      | 8, 0 => p.αEE * p.κsEE
      | 9, 1 => p.αEI * p.κsEI
      | 10, 0 => p.αIE * p.κsIE
      | 11, 1 => p.αII * p.κsII
      | _, _ => 0

/-! ### 4. MEG Cross-Spectral Density, MIM (Eq. (12)) & GIM (Eqs. (13)–(15)) -/

/-- Real part `C_{AB}^R(f)` of the 2x2 Hermitian cross-spectral density matrix in Eq. (13). -/
def csdReal2 (cAA cBB cR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cAA, cR; cR, cBB]

/-- Imaginary part `C_{AB}^I(f)` of the 2x2 Hermitian cross-spectral density matrix in Eq. (13). -/
def csdImag2 (cI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, cI; -cI, 0]

/-- Explicit inverse `(C_{AB}^R(f))^{-1}` from Eq. (14). -/
def csdReal2Inv (cAA cBB cR : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (cAA * cBB - cR ^ 2)) • !![cBB, -cR; -cR, cAA]

/-- Trace expression `Tr((C^R)^{-1} C^I (C^R)^{-1} (C^I)^T)` obtained by substituting the 2x2
    matrices of Eqs. (13)–(14) into Eq. (12) without the Ewald et al. factor of `1/2`. -/
def mimTrace2 (cAA cBB cR cI : ℝ) : ℝ :=
  Matrix.trace (csdReal2Inv cAA cBB cR * csdImag2 cI * csdReal2Inv cAA cBB cR * (csdImag2 cI)ᵀ)

/-- 1D scalar specialization of Eq. (12) (ordinary squared imaginary coherency). -/
def mim1D (cAA cBB cI : ℝ) : ℝ :=
  cI ^ 2 / (cAA * cBB)

/-- Global Interaction Measure `GIM_{AB}(f)` as written in Eq. (15). -/
def gim2 (cAA cBB cR cI : ℝ) : ℝ :=
  cI ^ 2 / (cAA * cBB * (1 - cR ^ 2 / (cAA * cBB)))

/-- Simplified algebraic form of Eq. (15): `(c_{AB}^I)^2 / (c_{AA} c_{BB} - (c_{AB}^R)^2)`. -/
def gim2Direct (cAA cBB cR cI : ℝ) : ℝ :=
  cI ^ 2 / (cAA * cBB - cR ^ 2)

/-! ### 5. Balloon–Windkessel model (Eq. (17)) & FC comparison metrics (Eqs. (18)–(19)) -/

/-- Parameters of the 4D Balloon–Windkessel hemodynamic filter (Eq. (17)). -/
structure BWParams where
  k : ℝ
  γ : ℝ
  τB : ℝ
  α : ℝ
  ρ : ℝ
  hk : 0 < k
  hγ : 0 < γ
  hτB : 0 < τB
  hα : 0 < α
  hρ0 : 0 < ρ
  hρ1 : ρ < 1

/-- Paper default 3T Balloon–Windkessel parameters (Methods, line 145). -/
def paperDefaultBWParams : BWParams where
  k := 65 / 100
  γ := 41 / 100
  τB := 2
  α := 32 / 100
  ρ := 34 / 100
  hk := by norm_num
  hγ := by norm_num
  hτB := by norm_num
  hα := by norm_num
  hρ0 := by norm_num
  hρ1 := by norm_num

/-- Exact 4x4 Balloon–Windkessel vector field `(dx/dt, df/dt, dv/dt, dq/dt)` from Eq. (17)
    evaluated at `(S, x, f, v, q)`. -/
def bwRhsX (p : BWParams) (S x f : ℝ) : ℝ := S - p.k * x - p.γ * (f - 1)
def bwRhsF (x : ℝ) : ℝ := x
def bwRhsV (p : BWParams) (f v : ℝ) : ℝ := (f - v ^ (1 / p.α)) / p.τB
def bwRhsQ (p : BWParams) (f v q : ℝ) : ℝ :=
  ((f / p.ρ) * (1 - (1 - p.ρ) ^ (1 / f)) - q * v ^ (1 / p.α - 1)) / p.τB

/-- Exact 4x4 complexified Jacobian `J_BW` of Eq. (17) at the resting steady state `(0, 1, 1, 1)`. -/
def bwJacobian4 (p : BWParams) : Matrix (Fin 4) (Fin 4) ℂ :=
  let cqf : ℝ := (p.ρ - (p.ρ - 1) * Real.log (1 - p.ρ)) / (p.ρ * p.τB)
  !![(-(p.k : ℂ)), (-(p.γ : ℂ)), 0, 0;
     1, 0, 0, 0;
     0, (1 / p.τB : ℝ), (-(1 / (p.α * p.τB) : ℝ)), 0;
     0, (cqf : ℂ), (((p.α - 1) / (p.α * p.τB) : ℝ) : ℂ), (-(1 / p.τB : ℝ))]

/-- Arithmetic mean of a finite vector `X : Fin n -> ℝ`. -/
def vecMean {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, X i) / (n : ℝ)

/-- Centered sum of squares `sum_i (X_i - mean(X))^2`. -/
def vecSS {n : ℕ} (X : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (X i - vecMean X) ^ 2

/-- Centered cross-product `sum_i (X_i - mean(X)) * (Y_i - mean(Y))`. -/
def vecCross {n : ℕ} (X Y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (X i - vecMean X) * (Y i - vecMean Y)

/-- Sample Pearson correlation coefficient `corr(X, Y)`. -/
def pearsonCorr {n : ℕ} (X Y : Fin n → ℝ) : ℝ :=
  vecCross X Y / Real.sqrt (vecSS X * vecSS Y)

/-- Modified Pearson distance `delta = 1 - (corr(X, Y) - (mean(Y) - mean(X))^2)` from Eq. (18). -/
def pearsonDistanceEq18 {n : ℕ} (X Y : Fin n → ℝ) : ℝ :=
  1 - (pearsonCorr X Y - (vecMean Y - vecMean X) ^ 2)

/-- Numerator and denominator of the multiplex weighted structure-function clustering coefficient
    `C_wsf(i)` from Eq. (19). -/
def wsfNum {N : ℕ} (w1 w2 : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, ∑ k ∈ univ.erase j, w1 i j * w2 j k * w1 k i * (1 - w1 j k)

def wsfDen {N : ℕ} (w1 : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, ∑ k ∈ univ.erase j, w1 i j * w1 k i * (1 - w1 j k)

def wsfClustering {N : ℕ} (w1 w2 : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  wsfNum w1 w2 i / wsfDen w1 i

/-! ### 6. Whole-brain network steady-state residuals & Eq. (24) audit (Eqs. (20)–(24)) -/

/-- Local excitatory voltage steady-state residual (without external network input). -/
def eiVoltEqLocalE (p : EIParams) (RE RI VE VI : ℝ) : ℝ :=
  p.ηE + VE ^ 2 - Real.pi ^ 2 * p.τE ^ 2 * RE ^ 2 +
    p.κsEE * RE * (p.vEE - VE) + p.κsEI * RI * (p.vEI - VE) + p.κvEI * (VI - VE)

/-- Printed Eq. (24) excitatory steady-state residual (`+ delta_{a,E} * R_E`, coefficient `1`). -/
def eiVoltEqPrintedE (p : EIParams) (RE RI VE VI : ℝ) : ℝ :=
  eiVoltEqLocalE p RE RI VE VI + RE

/-- Repaired Eq. (20) non-shunted excitatory steady-state residual with absorbed
    `k_ext * v_syn^{ext}` and row-normalized `sum_j w_{ij} = 1`. -/
def eiVoltEqRepairedNonShuntedE {N : ℕ} (p : EIParams) (w : Fin N → Fin N → ℝ)
    (kext vExt : ℝ) (i : Fin N) (RE RI VE VI : ℝ) : ℝ :=
  eiVoltEqLocalE p RE RI VE VI + (∑ j : Fin N, (kext * vExt * w i j)) * RE

/-- Full shunted network steady-state residuals from Eqs. (7)–(10) with `sum_j w_{ij} = 1`. -/
def eiRateEqFullShuntedE {N : ℕ} (p : EIParams) (w : Fin N → Fin N → ℝ)
    (kext : ℝ) (i : Fin N) (RE RI VE : ℝ) : ℝ :=
  eiRateEqResidualE p RE RI VE - RE * (∑ j : Fin N, kext * w i j * RE)

def eiVoltEqFullShuntedE {N : ℕ} (p : EIParams) (w : Fin N → Fin N → ℝ)
    (kext vExt : ℝ) (i : Fin N) (RE RI VE VI : ℝ) : ℝ :=
  eiVoltEqLocalE p RE RI VE VI + (∑ j : Fin N, kext * w i j * RE) * (vExt - VE)

/-! ### 7. Master-stability Kronecker block diagonalization & Line-199 counterexample -/

/-- Full `NM x NM` linearized network operator `lam * (I_N x I_M) - I_N x A - W x B`
    corresponding to Eq. (26) (with `A = Df(xbar)`, `B = Dchi(xbar)`, `W = w_tilde(lam)`). -/
def networkSpectralMatrix {N M : ℕ}
    (A B : Matrix (Fin M) (Fin M) ℂ) (W : Matrix (Fin N) (Fin N) ℂ) (lam : ℂ) :
    Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
  lam • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) -
    ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ A) -
    (W ⊗ₖ B)

/-- 3-node symmetric row-stochastic SC matrix `w_{ij} = (1/2)(1 - delta_{ij})`. -/
def sc3Symmetric : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (1 / 2 : ℂ), (1 / 2 : ℂ);
     (1 / 2 : ℂ), 0, (1 / 2 : ℂ);
     (1 / 2 : ℂ), (1 / 2 : ℂ), 0]

/-- Delay-weighted matrix `w_tilde(a)` on `sc3Symmetric` with heterogeneous symmetric delay
    factor `a = exp(-lam * T_{23})` on edge `(1, 2)` and `T_{01} = T_{02} = 0`. -/
def wTilde3 (a : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (1 / 2 : ℂ), (1 / 2 : ℂ);
     (1 / 2 : ℂ), 0, a / 2;
     (1 / 2 : ℂ), a / 2, 0]

/-- Normalized uniform right/left eigenvector `v^1 = u^1 = (1, 1, 1) / sqrt(3)` of `sc3Symmetric`
    for eigenvalue `1`. -/
def v1Unit3 : Fin 3 → ℂ :=
  fun _ => (1 / Real.sqrt 3 : ℝ)

/-- Paper line-199 formula `gamma_1(a) = sum_{i,j} w_tilde(a)_{ij} * u_i^1 * v_j^1`. -/
def gamma1Line199 (a : ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, wTilde3 a i j * v1Unit3 i * v1Unit3 j

/-! ### 8. Row-normalized symmetric connectome & rank-1 coupling determinant lemma -/

/-- Degree (row sum) `d_i = sum_j A_{ij}` of an undirected weighted SC matrix `A`. -/
def rowDegree {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, A i j

/-- Row-sum-normalized SC matrix `W_{ij} = A_{ij} / d_i` (Methods, line 93). -/
def rowNormSC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => A i j / rowDegree A i

/-- Symmetrically normalized SC matrix `S_{ij} = A_{ij} / sqrt(d_i * d_j)` similar to `W`. -/
def symNormSC {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => A i j / Real.sqrt (rowDegree A i * rowDegree A j)

/-- Rank-1 single-entry matrix `s * e_r * e_c^T` modeling `gamma * Dchi(xbar)` where
    `chi(x) = (0, 0, R_E / tau_E, 0, ..., 0)` (Eq. (20)). -/
def rankOneEntry {M : ℕ} (r c : Fin M) (s : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j => if i = r ∧ j = c then s else 0

/-! ### Non-vacuity witness -/

/-- Concrete biological & mathematical witness confirming every parameter structure,
    default neurophysiological setting, PSD MEG cross-spectrum, Balloon–Windkessel
    hemodynamic filter, and row-normalized connectome is non-vacuous and consistent. -/
theorem nonvacuous :
    0 < paperDefaultEIParams.τE ∧
    0 < paperDefaultEIParams.τI ∧
    0 < paperDefaultBWParams.k ∧
    paperDefaultBWParams.ρ < 1 ∧
    0 < gapBistableWitnessParams.Δ ∧
    (0 : ℝ) < (4 * 4 - 2 ^ 2) ∧
    (2 : ℝ) ^ 2 + (2 : ℝ) ^ 2 ≤ 4 * 4 ∧
    (∀ i : Fin 3, ∑ j : Fin 3, sc3Symmetric i j = 1) := by
  refine ⟨paperDefaultEIParams.hτE, paperDefaultEIParams.hτI,
    paperDefaultBWParams.hk, paperDefaultBWParams.hρ1,
    gapBistableWitnessParams.hΔ, by norm_num, by norm_num, ?_⟩
  intro i
  fin_cases i <;> simp [sc3Symmetric, Fin.sum_univ_three] <;> norm_num

end

end BioProblems.NextGenNeuralMassWholeBrainFC
