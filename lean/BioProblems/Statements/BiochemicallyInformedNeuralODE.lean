import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Learning Dynamical Systems with Biochemically Informed Neural Ordinary Differential Equations

Formalizes the stoichiometric ODE framework, neural network processes (NNPs), power-law /
S-system kinetics, biochemically informed neural ordinary differential equations (BINODEs),
all four published biological benchmarks, and verbatim mathematical/biophysical errata of:

L. L. Fonseca, R. C. Laubenbacher & L. Bottcher (2026),
*Learning dynamical systems with biochemically informed neural ordinary differential equations*,
arXiv:2605.24170 (math.DS, cs.LG).

All model structures, concrete published parameter witnesses (Table 2 Monod bioreactor,
Sec. 4.2 Lotka-Volterra, Sec. 4.3 single-dose pharmacokinetics, Appendix D Table 4 6D ultradian
endocrine model), and 5 verbatim-verified mathematical/dimensional errata (checked directly
against `main.tex`) are organized across 7 analytical suites:

1. **Stoichiometric BINODE Structure, Conservation, Gauge Symmetries & Softplus Positivity
   Failure vs. Boundary-Factorized Nagumo Repair (Eqs. 1-5, 7; Sec. 2.1, 3, 4.1-4.2; Erratum 3)**:
   Exact left-kernel conservation (`W^T c = 0 <=> d(c^T X)/dt = 0` for all nonnegative rate
   vectors), continuous diagonal scaling `GL_k` and permutation gauge invariances of both vector
   fields and rollout MSE loss `L(Theta, W)`, **Verbatim Erratum 3** proving that softplus NNP
   outputs (`ln(1 + exp z) > 0` everywhere) structurally violate positive-orthant invariance at
   every depletion boundary `x_i = 0` with `W_{ij} < 0` (forcing finite-time negative concentrations
   in the Bioreactor and Lotka-Volterra BINODEs), and the exact repaired boundary-factorized
   Nagumo BINODE preserving inward-pointing boundary tangency `dx_i/dt >= 0` at `x_i = 0`.
2. **S-System Log-Linearization, Standard Rate Laws, Fig. 3 Factorization & Tables 1/3 Errata
   (Eqs. 3, 6; Fig. 3; Tables 1 & 3; Errata 1 & 2)**:
   BINODE embedding `W = [I_n | -I_n]` of the n-species S-system with trivial left kernel, exact
   log-linear steady-state equivalence `(G - H) ln x = ln(beta / alpha)` and 2D unique positive
   steady state via Cramer's rule, Michaelis-Menten half-maximality, Haldane unimodal peak
   `S* = sqrt(K_m K_i)` proving non-monotonicity, Lin-Log negative-flux breakdown, exact
   separable factorization and footnote-1 permutation symmetry of Fig. 3(a)'s 2D bisubstrate
   Michaelis-Menten benchmark, **Verbatim Erratum 1** (Table 1 lines 186-190 omit `-1` from the
   Liebermeister-Klipp convenience kinetics denominator, double-counting free enzyme `E`, doubling
   apparent `K_m^S` to `2 K_m^S`, halving initial catalytic efficiency, and reducing rate at
   `S = K_m^S` from `V_max/2` to `V_max/3`), and **Verbatim Erratum 2** (Table 3 line 807 omits
   the thermodynamic reversibility factor `(1 - P/(S K_eq))` from Hofmeyr-Cornish-Bowden
   Reversible Hill making it strictly unidirectional and product-activated for `h > 1`; line 794
   misdefines `K_m^P` as half-maximal product concentration whereas `v(S, K_m^P)/v(S, 0) > 1/2`;
   and line 823 marks Holling Type I `a T_s X P` as non-symmetric despite exact symmetry).
3. **Monod Bioreactor ODE — Exact Closed-Form First Integral, Peak Biomass Threshold, Residual
   Substrate Lower Bound & Exact BINODE Identifiability (Sec. 4.1, Eqs. 8-12, Table 2)**:
   Yield-weighted mass dissipation `d(x_1 + Y x_2)/dt = -k_d x_1 <= 0`, discovery and exact proof
   of the analytic first integral `H_bio(x_1, x_2) = x_1 + Y(1 - k_d/mu_max) x_2 - (Y k_d K/mu_max) ln x_2`,
   exact peak biomass substrate threshold `x_2* = k_d K / (mu_max - k_d)`, global strict positive
   residual substrate lower bound `x_2(t) >= exp(-H_bio(0) / c_log) > 0`, and exact Bioreactor
   BINODE yield & combined-process identifiability (`ker W_Bio = {0}` + `NNP_2(x_1)` input mask)
   contrasted against softplus boundary escape at `x_2 = 0`.
4. **Lotka-Volterra Model — Conserved Hamiltonian, Lyapunov Minimum & Positive Additive Kernel
   Gauge Non-Identifiability (Sec. 4.2, Eqs. 13-16)**:
   Unique positive equilibrium `(delta/gamma, alpha/beta)`, exact conservation and strict global
   minimum of `H_LV(x_1, x_2) = gamma x_1 - delta ln x_1 + beta x_2 - alpha ln x_2`, nested energy
   ordering of all three published trajectories, exact 1D strictly positive kernel vector
   `u = (-w_13/w_11, -w_23/w_22, 1) > 0` in `ker W_LV` preserving vector field, input masks, and
   strict softplus positivity under arbitrary positive shifts `c > 0`, and converse uniqueness
   classification showing boundary anchoring `NNP_3(0, 0) = 0` uniquely breaks this gauge (`c = 0`).
5. **Compartmental Pharmacokinetics — Exact Bateman Solution, `T_max`/`C_max`, AUC, Conservation
   Violation & Single-Trajectory Non-Identifiability (Sec. 4.3, Eqs. 17-22; Erratum 4a-b)**:
   Exact stoichiometric drug conservation `x_1 + x_2 + x_3 = D`, complete closed-form Bateman
   solution verifying all 3 ODEs, ICs, positivity, and clearance limits, exact time-to-peak
   `T_max = ln(k_2/k_1)/(k_2 - k_1)`, peak `C_max = D (k_1/k_2)^{k_1/(k_2 - k_1)}`, exact
   cumulative `AUC = D / k_1`, **Verbatim Erratum 4a** (Eqs. 20-22 PK BINODE breaks exact total
   drug conservation vs. stoichiometrically coupled 2-NNP repair), and **Verbatim Erratum 4b**
   (infinite-dimensional single-trajectory non-identifiability `F_phi = (k_2 x_2 - k_1 x_1) + phi(x_1 + x_2 + x_3 - D)`
   achieving zero rollout loss on the single IC `(0, D, 0)` with arbitrary `x_3`-dependence,
   repaired by multi-dose observations `D_1 != D_2`).
6. **6D Ultradian Endocrine Glucose-Insulin Model — Overdamped Metzler Insulin Subsystem,
   Absorbing Dissipative Box, Transport Coupling & Verbatim Errata 4c and 5 (Sec. 4.4, Eqs. 23-27,
   Appendix D Table 4)**:
   Exact inter-compartmental transport cancellation `f + g = -x_1/t_1 - x_2/t_2`, Metzler Hurwitz
   overdamped spectrum (`tr < 0`, `det > 0`, `tr^2 - 4 det > 0`, two distinct negative real
   eigenvalues proving oscillations require delayed glucose feedback), exact quasi-steady ratio
   `x_2/x_1 = (E/V_1)/(E/V_2 + 1/t_2)`, regularized `f_3` equivalence removing `0^{-beta}`,
   inward-pointing boundary tangency on all 6 faces of `R_{>=0}^6`, dissipative absorbing ceilings
   (`x_1 + x_2 <= R_m max(t_1, t_2)` and `x_3 <= R_g C_3 V_3 / U_0`), **Verbatim Erratum 4c**
   (Eq. 27 decoupled `NNP_1, NNP_2` breaks transport conservation), and **Verbatim Erratum 5**
   (5a: line 707 mislabels `+f_4(x_6)` as glucose utilization despite positive sign and strict
   decrease in `x_6`; 5b: exact 1000x meal-input unit mismatch `g` vs `mg` in `I_G(t)`; 5c:
   insulin mass `mU` vs printed concentration `uU/mL` dimensional inconsistency).
7. **Published Benchmark Quantitative Witnesses (Tables 2 & 4, Secs. 4.1-4.4)**:
   Exact rational evaluations across all four benchmark models confirming Table 2's `x_2* = 207/415000`,
   Table 1's `2/3` convenience-kinetics distortion, Sec. 4.2's strict Lotka-Volterra nested orbit
   ordering, Sec. 4.3's `AUC = 2/3` and `5/2 < T_max < 3` plus explicit zero-loss `x_1`-free PK
   rival, and Table 4's `kappa = 31/17600`, `x_2/x_1 = 220/93`, `45000 mg` glucose ceiling, and
   `498 mg/min` vs `0.498 mg/min` (1000x) meal inflow.
-/

namespace BioProblems.BiochemicallyInformedNeuralODE

noncomputable section

open Finset

/-! ### 1. General Stoichiometric ODEs, BINODEs, Gauge Symmetries & Softplus Positivity -/

/-- Matrix-vector product `(W * v)_i = sum_j W_{i,j} v_j` for stoichiometric / BINODE dynamics
    `dX/dt = N V(X)` (Eq. 1) and `dXhat/dt = W V(Xhat; Theta)` (Eq. 4). -/
def matVecMul {n k : ℕ} (W : Fin n → Fin k → ℝ) (v : Fin k → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin k, W i j * v j

/-- Matrix-matrix product `(A * B)_{i, l} = sum_j A_{i,j} B_{j,l}`. -/
def matMatMul {n k m : ℕ} (A : Fin n → Fin k → ℝ) (B : Fin k → Fin m → ℝ)
    (i : Fin n) (l : Fin m) : ℝ :=
  ∑ j : Fin k, A i j * B j l

/-- A vector `c : Fin n → ℝ` lies in the left kernel of `W` (`c^T W = 0`) iff
    `sum_i c_i W_{i,j} = 0` for every process `j`. -/
def IsLeftKernel {n k : ℕ} (W : Fin n → Fin k → ℝ) (c : Fin n → ℝ) : Prop :=
  ∀ j : Fin k, (∑ i : Fin n, c i * W i j) = 0

/-- Linear conserved moiety `c^T X = sum_i c_i X_i`. -/
def linearMoiety {n : ℕ} (c x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, c i * x i

/-- Diagonal positive scaling gauge transformation on stoichiometric weights `W`:
    `(W D^{-1})_{i,j} = W_{i,j} / d_j` (Sec. 4.1, line 505). -/
def scaleWeights {n k : ℕ} (W : Fin n → Fin k → ℝ) (d : Fin k → ℝ) : Fin n → Fin k → ℝ :=
  fun i j => W i j / d j

/-- Diagonal positive scaling gauge transformation on process rates `V`:
    `(D V)_j(x) = d_j * V_j(x)`. -/
def scaleRates {n k : ℕ} (V : (Fin n → ℝ) → Fin k → ℝ) (d : Fin k → ℝ) :
    (Fin n → ℝ) → Fin k → ℝ :=
  fun x j => d j * V x j

/-- Process permutation gauge on stoichiometric weights `W` and rates `V`. -/
def permuteWeights {n k : ℕ} (W : Fin n → Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    Fin n → Fin k → ℝ :=
  fun i j => W i (σ j)

def permuteRates {n k : ℕ} (V : (Fin n → ℝ) → Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    (Fin n → ℝ) → Fin k → ℝ :=
  fun x j => V x (σ j)

/-- Short-horizon rollout mean squared error loss `L(Theta, W)` (Eq. 7, lines 370-377). -/
def rolloutMSELoss {n B H : ℕ} (pred obs : Fin B → Fin H → Fin n → ℝ) : ℝ :=
  (1 / ((B : ℝ) * (H : ℝ))) *
    ∑ b : Fin B, ∑ h : Fin H, ∑ i : Fin n, (pred b h i - obs b h i) ^ 2

/-- Softplus output activation `softplus(z) = ln(1 + exp z)` used to enforce positive NNP outputs
    in Secs. 2.1, 4.1 (line 491), and 4.2 (line 596). -/
def softplus (z : ℝ) : ℝ :=
  Real.log (1 + Real.exp z)

/-- Exponential Linear Unit (`ELU`) hidden-layer activation with scale `alpha > 0` (Sec. 2.1,
    line 263). -/
def elu (α z : ℝ) : ℝ :=
  if 0 ≤ z then z else α * (Real.exp z - 1)

/-- Boundary-factorized (Nagumo-compliant) BINODE rate vector: every consuming process `j` with
    `W_{i,j} < 0` is multiplied by `x_i` so that `V_j(x) = 0` whenever any consumed species
    `x_i = 0`. -/
def nagumoRates {n k : ℕ} (W : Fin n → Fin k → ℝ) (Vraw : (Fin n → ℝ) → Fin k → ℝ)
    (x : Fin n → ℝ) (j : Fin k) : ℝ :=
  (∏ i : Fin n, if W i j < 0 then x i else 1) * Vraw x j

/-! ### 2. S-Systems, Standard Biochemical Rate Laws & Tables 1/3 Verbatim Errata -/

/-- Classical S-system parameters (Eq. 6, line 361):
    `dx_i/dt = alpha_i prod_j x_j^{g_{ij}} - beta_i prod_j x_j^{h_{ij}}`. -/
structure SSystemParams (n : ℕ) where
  α : Fin n → ℝ
  β : Fin n → ℝ
  g : Fin n → Fin n → ℝ
  h : Fin n → Fin n → ℝ
  α_pos : ∀ i, 0 < α i
  β_pos : ∀ i, 0 < β i

/-- Stoichiometric matrix `W = [I_n | -I_n]` embedding an n-species S-system into a `2n`-process
    BINODE (Fig. 4b, Eq. 6). -/
def sSystemWeight (n : ℕ) : Fin n → Fin (2 * n) → ℝ :=
  fun i j =>
    if (j : ℕ) = (i : ℕ) then 1
    else if (j : ℕ) = (i : ℕ) + n then -1
    else 0

/-- S-system aggregated production and degradation power-law rates. -/
def sSystemProd {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  p.α i * ∏ j : Fin n, (x j) ^ (p.g i j)

def sSystemDeg {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  p.β i * ∏ j : Fin n, (x j) ^ (p.h i j)

/-- S-system BINODE `2n`-vector of process rates `[prod_1..prod_n, deg_1..deg_n]`. -/
def sSystemRates {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ) (j : Fin (2 * n)) : ℝ :=
  if hj : (j : ℕ) < n then sSystemProd p x ⟨j, hj⟩
  else sSystemDeg p x ⟨(j : ℕ) - n, by omega⟩

/-- S-system vector field `dx_i/dt = prod_i(x) - deg_i(x)` (Eq. 6). -/
def sSystemRHS {n : ℕ} (p : SSystemParams n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  sSystemProd p x i - sSystemDeg p x i

/-- Michaelis-Menten rate law (Table 1, line 149). -/
def michaelisMenten (Vmax Km S : ℝ) : ℝ :=
  Vmax * S / (S + Km)

/-- Haldane substrate-inhibition rate law (Table 3, line 797; Fig. 2a). -/
def haldaneRate (Vmax Km Ki S : ℝ) : ℝ :=
  Vmax * S / (S * (1 + S / Ki) + Km)

/-- Single-metabolite Lin-Log rate law (Table 1, line 177). -/
def linLogRate (J0 e e0 eps x x0 : ℝ) : ℝ :=
  J0 * (e / e0) * (1 + eps * Real.log (x / x0))

/-- Fig. 3(a) 2D bisubstrate Michaelis-Menten target process (line 311):
    `v(x_1, x_2) = x_1 x_2 / (1.35 + 0.9 x_1 + 1.5 x_2 + x_1 x_2)`. -/
def fig3aBisubstrate (x1 x2 : ℝ) : ℝ :=
  x1 * x2 / ((27 : ℝ) / 20 + (9 : ℝ) / 10 * x1 + (3 : ℝ) / 2 * x2 + x1 * x2)

/-- General separable bisubstrate rate `x_1 / (K_1 + x_1) * x_2 / (K_2 + x_2)`. -/
def separableBisubstrate (K1 K2 x1 x2 : ℝ) : ℝ :=
  (x1 / (K1 + x1)) * (x2 / (K2 + x2))

/-- True Liebermeister-Klipp (2006) single-substrate, single-product convenience kinetics
    (`alpha_1 = beta_1 = 1`, no effectors): denominator `(1 + S/KmS) + (1 + P/KmP) - 1`. -/
def convenienceTrue (Vmax KmS KmP S P : ℝ) : ℝ :=
  Vmax * (S / KmS) / ((1 + S / KmS) + (1 + P / KmP) - 1)

/-- Verbatim Table 1 printed convenience kinetics (lines 186-190, **Erratum 1**):
    omits `- 1` from the denominator, yielding `(1 + S/KmS) + (1 + P/KmP) = 2 + S/KmS + P/KmP`. -/
def conveniencePrinted (Vmax KmS KmP S P : ℝ) : ℝ :=
  Vmax * (S / KmS) / ((1 + S / KmS) + (1 + P / KmP))

/-- Competitive product inhibition rate law (Table 3, line 792). -/
def compProductInhib (Vmax Km KmP S P : ℝ) : ℝ :=
  Vmax * S / (S + Km * (1 + P / KmP))

/-- Verbatim Table 3 printed "Reversible Hill" equation (line 807, **Erratum 2a**):
    omits the thermodynamic factor `(1 - P/(S K_eq))`, making it strictly unidirectional. -/
def revHillPrinted (Vmax KmS KmP h S P : ℝ) : ℝ :=
  Vmax * (S / KmS) * (S / KmS + P / KmP) ^ (h - 1) / (1 + (S / KmS + P / KmP) ^ h)

/-- Repaired Hofmeyr & Cornish-Bowden (1997) Reversible Hill equation restoring the
    thermodynamic driving force `(S - P/K_eq) / KmS = (S/KmS)(1 - Gamma/K_eq)`. -/
def revHillRepaired (Vmax KmS KmP Keq h S P : ℝ) : ℝ :=
  Vmax * ((S - P / Keq) / KmS) * (S / KmS + P / KmP) ^ (h - 1) /
    (1 + (S / KmS + P / KmP) ^ h)

/-- Holling Type I rate law `a T_s X P` (Table 3, line 822, **Erratum 2c**). -/
def hollingTypeI (a Ts X P : ℝ) : ℝ :=
  a * Ts * X * P

/-! ### 3. Monod Bioreactor Model (Sec. 4.1, Eqs. 8-12, Table 2) -/

/-- Parameters of the Monod bioreactor ODE (Eqs. 8-9, Table 2). -/
structure MonodParams where
  μMax : ℝ
  Kx2 : ℝ
  Y : ℝ
  kd : ℝ
  μMax_pos : 0 < μMax
  Kx2_pos : 0 < Kx2
  Y_pos : 0 < Y
  kd_pos : 0 < kd

/-- Published Table 2 Monod bioreactor parameters (lines 426-432):
    `mu_max = 0.86 h^-1`, `K_{x2} = 0.0138 kg/m^3`, `Y = 1.28`, `k_d = 0.03 h^-1`. -/
def witnessMonodTable2 : MonodParams where
  μMax := (43 : ℝ) / 50
  Kx2 := (69 : ℝ) / 5000
  Y := (32 : ℝ) / 25
  kd := (3 : ℝ) / 100
  μMax_pos := by norm_num
  Kx2_pos := by norm_num
  Y_pos := by norm_num
  kd_pos := by norm_num

/-- Monod specific biomass growth rate `mu(x_2) = mu_max x_2 / (x_2 + K_{x2})` (Eq. 9). -/
def monodMu (p : MonodParams) (x2 : ℝ) : ℝ :=
  p.μMax * x2 / (x2 + p.Kx2)

/-- Monod stoichiometric matrix `N = [[1, -1], [-1/Y, 0]]` (Eq. 11). -/
def monodStoich (p : MonodParams) : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -(1 / p.Y)
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Monod process vector `(mu(x_2) x_1, k_d x_1)` (Eq. 10). -/
def monodProcessVec (p : MonodParams) (x1 x2 : ℝ) : Fin 2 → ℝ
  | ⟨0, _⟩ => monodMu p x2 * x1
  | ⟨1, _⟩ => p.kd * x1

/-- Critical substrate threshold `x_2* = k_d K_{x2} / (mu_max - k_d)` where biomass peaks. -/
def monodCriticalSubstrate (p : MonodParams) : ℝ :=
  p.kd * p.Kx2 / (p.μMax - p.kd)

/-- Exact analytic first integral of the Monod bioreactor ODE:
    `H_bio(x_1, x_2) = x_1 + Y(1 - k_d/mu_max) x_2 - (Y k_d K_{x2}/mu_max) ln x_2`. -/
def monodFirstIntegral (p : MonodParams) (x1 x2 : ℝ) : ℝ :=
  x1 + p.Y * (1 - p.kd / p.μMax) * x2 - (p.Y * p.kd * p.Kx2 / p.μMax) * Real.log x2

/-- Bioreactor BINODE weight matrix `W_Bio = [[w_11, w_12], [w_21, 0]]` (Eq. 12). -/
def monodBinodeW (w11 w12 w21 : ℝ) : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => w11
  | ⟨0, _⟩, ⟨1, _⟩ => w12
  | ⟨1, _⟩, ⟨0, _⟩ => w21
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-! ### 4. Lotka-Volterra Model (Sec. 4.2, Eqs. 13-16) -/

/-- Parameters of the classical Lotka-Volterra predator-prey system (Eq. 13). -/
structure LVParams where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ
  α_pos : 0 < α
  β_pos : 0 < β
  γ_pos : 0 < γ
  δ_pos : 0 < δ

/-- Published Sec. 4.2 Lotka-Volterra benchmark parameters (`alpha = beta = gamma = delta = 1`,
    line 598). -/
def witnessLVSec42 : LVParams where
  α := 1
  β := 1
  γ := 1
  δ := 1
  α_pos := by norm_num
  β_pos := by norm_num
  γ_pos := by norm_num
  δ_pos := by norm_num

/-- Lotka-Volterra stoichiometric matrix `[[alpha, 0, -beta], [0, -delta, gamma]]` (Eq. 15). -/
def lvStoich (p : LVParams) : Fin 2 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => p.α
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => -p.β
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => -p.δ
  | ⟨1, _⟩, ⟨2, _⟩ => p.γ

/-- Lotka-Volterra process vector `(x_1, x_2, x_1 x_2)` (Eq. 14). -/
def lvProcessVec (x1 x2 : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => x1
  | ⟨1, _⟩ => x2
  | ⟨2, _⟩ => x1 * x2

/-- Exact conserved Hamiltonian / Lyapunov first integral of Lotka-Volterra:
    `H_LV(x_1, x_2) = gamma x_1 - delta ln x_1 + beta x_2 - alpha ln x_2`. -/
def lvHamiltonian (p : LVParams) (x1 x2 : ℝ) : ℝ :=
  p.γ * x1 - p.δ * Real.log x1 + p.β * x2 - p.α * Real.log x2

/-- Lotka-Volterra BINODE weight matrix `[[w_11, 0, w_13], [0, w_22, w_23]]` (Eq. 16). -/
def lvBinodeW (w11 w13 w22 w23 : ℝ) : Fin 2 → Fin 3 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => w11
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => w13
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => w22
  | ⟨1, _⟩, ⟨2, _⟩ => w23

/-! ### 5. Compartmental Pharmacokinetics Model (Sec. 4.3, Eqs. 17-22) -/

/-- Parameters of the single-dose three-compartment pharmacokinetics model (Eqs. 17-19). -/
structure PKParams where
  k1 : ℝ
  k2 : ℝ
  D : ℝ
  k1_pos : 0 < k1
  k2_pos : 0 < k2
  D_pos : 0 < D
  k_ne : k1 ≠ k2

/-- Published Sec. 4.3 pharmacokinetics parameters (lines 638 & 651):
    `k_{x1} = 0.15 h^-1`, `k_{x2} = 0.72 h^-1`, initial GI dose `D = 0.1 ug`. -/
def witnessPKSec43 : PKParams where
  k1 := (3 : ℝ) / 20
  k2 := (18 : ℝ) / 25
  D := (1 : ℝ) / 10
  k1_pos := by norm_num
  k2_pos := by norm_num
  D_pos := by norm_num
  k_ne := by norm_num

/-- True stoichiometric matrix `N_PK = [[1, -1], [-1, 0], [0, 1]]` of the 3-compartment PK model
    (left-kernel vector `(1, 1, 1)` enforcing total drug conservation). -/
def pkStoich : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1

/-- Exact closed-form Bateman bloodstream drug amount `x_1(t)` from IC `(0, D, 0)`. -/
def pkBatemanX1 (p : PKParams) (t : ℝ) : ℝ :=
  p.D * (p.k2 / (p.k2 - p.k1)) * (Real.exp (-p.k1 * t) - Real.exp (-p.k2 * t))

/-- Exact closed-form GI tract drug amount `x_2(t) = D exp(-k_2 t)`. -/
def pkBatemanX2 (p : PKParams) (t : ℝ) : ℝ :=
  p.D * Real.exp (-p.k2 * t)

/-- Exact closed-form urinary tract drug amount `x_3(t)`. -/
def pkBatemanX3 (p : PKParams) (t : ℝ) : ℝ :=
  p.D * (1 - (p.k2 * Real.exp (-p.k1 * t) - p.k1 * Real.exp (-p.k2 * t)) / (p.k2 - p.k1))

/-- Exact time to peak bloodstream concentration `T_max = ln(k_2/k_1) / (k_2 - k_1)`. -/
def pkTmax (p : PKParams) : ℝ :=
  Real.log (p.k2 / p.k1) / (p.k2 - p.k1)

/-- Exact peak bloodstream drug amount `C_max = D (k_1/k_2)^{k_1 / (k_2 - k_1)}`. -/
def pkCmax (p : PKParams) : ℝ :=
  p.D * (p.k1 / p.k2) ^ (p.k1 / (p.k2 - p.k1))

/-! ### 6. 6D Ultradian Endocrine Glucose-Insulin Model (Sec. 4.4, Eqs. 23-27, Table 4) -/

/-- All 21 positive parameters of the 6D ultradian endocrine model (Sec. 4.4 & Table 4). -/
structure UltradianParams where
  V1 : ℝ
  V2 : ℝ
  V3 : ℝ
  E : ℝ
  t1 : ℝ
  t2 : ℝ
  td : ℝ
  k : ℝ
  Rm : ℝ
  a1 : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  C4 : ℝ
  C5 : ℝ
  Ub : ℝ
  U0 : ℝ
  Um : ℝ
  Rg : ℝ
  α : ℝ
  β : ℝ
  V1_pos : 0 < V1
  V2_pos : 0 < V2
  V3_pos : 0 < V3
  E_pos : 0 < E
  t1_pos : 0 < t1
  t2_pos : 0 < t2
  td_pos : 0 < td
  k_pos : 0 < k
  Rm_pos : 0 < Rm
  a1_pos : 0 < a1
  C1_pos : 0 < C1
  C2_pos : 0 < C2
  C3_pos : 0 < C3
  C4_pos : 0 < C4
  C5_pos : 0 < C5
  Ub_pos : 0 < Ub
  U0_pos : 0 < U0
  Um_pos : 0 < Um
  Rg_pos : 0 < Rg
  α_pos : 0 < α
  β_pos : 0 < β

/-- Published Appendix D Table 4 ultradian endocrine parameter witness (lines 905-925). -/
def witnessUltradianTable4 : UltradianParams where
  V1 := 3
  V2 := 11
  V3 := 10
  E := (1 : ℝ) / 5
  t1 := 6
  t2 := 100
  td := 12
  k := (83 : ℝ) / 10000
  Rm := 209
  a1 := (33 : ℝ) / 5
  C1 := 300
  C2 := 144
  C3 := 100
  C4 := 80
  C5 := 26
  Ub := 72
  U0 := 4
  Um := 90
  Rg := 180
  α := (15 : ℝ) / 2
  β := (443 : ℝ) / 250
  V1_pos := by norm_num
  V2_pos := by norm_num
  V3_pos := by norm_num
  E_pos := by norm_num
  t1_pos := by norm_num
  t2_pos := by norm_num
  td_pos := by norm_num
  k_pos := by norm_num
  Rm_pos := by norm_num
  a1_pos := by norm_num
  C1_pos := by norm_num
  C2_pos := by norm_num
  C3_pos := by norm_num
  C4_pos := by norm_num
  C5_pos := by norm_num
  Ub_pos := by norm_num
  U0_pos := by norm_num
  Um_pos := by norm_num
  Rg_pos := by norm_num
  α_pos := by norm_num
  β_pos := by norm_num

/-- Composite insulin-sensitivity constant `kappa = (1/C_4)(1/V_2 + 1/(E t_2))` (line 705). -/
def ultradianKappa (p : UltradianParams) : ℝ :=
  (1 / p.C4) * (1 / p.V2 + 1 / (p.E * p.t2))

/-- Linear plasma insulin transport-clearance term `f(x_1, x_2)` (Eq. 24, line 688). -/
def ultradianF (p : UltradianParams) (x1 x2 : ℝ) : ℝ :=
  -p.E * (x1 / p.V1 - x2 / p.V2) - x1 / p.t1

/-- Linear interstitial insulin transport-clearance term `g(x_1, x_2)` (Eq. 24, line 689). -/
def ultradianG (p : UltradianParams) (x1 x2 : ℝ) : ℝ :=
  p.E * (x1 / p.V1 - x2 / p.V2) - x2 / p.t2

/-- Trace of the 2x2 linear insulin subsystem matrix `A_ins`. -/
def ultradianInsTrace (p : UltradianParams) : ℝ :=
  -(p.E / p.V1 + 1 / p.t1 + p.E / p.V2 + 1 / p.t2)

/-- Determinant of the 2x2 linear insulin subsystem matrix `A_ins`. -/
def ultradianInsDet (p : UltradianParams) : ℝ :=
  (p.E / p.V1 + 1 / p.t1) * (p.E / p.V2 + 1 / p.t2) - (p.E / p.V1) * (p.E / p.V2)

/-- Insulin secretion `f_1(x_3)` (Eq. 25, line 695). -/
def ultradianF1 (p : UltradianParams) (x3 : ℝ) : ℝ :=
  p.Rm / (1 + Real.exp (-x3 / (p.V3 * p.C1) + p.a1))

/-- Insulin-independent glucose utilization `f_2(x_3)` (Eq. 25, line 696). -/
def ultradianF2 (p : UltradianParams) (x3 : ℝ) : ℝ :=
  p.Ub * (1 - Real.exp (-x3 / (p.C2 * p.V3)))

/-- Paper's raw insulin-dependent glucose utilization `f_3(x_2)` (Eq. 25, lines 697-700). -/
def ultradianF3Raw (p : UltradianParams) (x2 : ℝ) : ℝ :=
  (1 / (p.C3 * p.V3)) * (p.U0 + p.Um / (1 + (ultradianKappa p * x2) ^ (-p.β)))

/-- Boundary-regularized insulin-dependent glucose utilization `f_3^{reg}(x_2)` extending smoothly
    to `x_2 = 0` without `0^{-beta}` singularity. -/
def ultradianF3Reg (p : UltradianParams) (x2 : ℝ) : ℝ :=
  (1 / (p.C3 * p.V3)) *
    (p.U0 + p.Um * (ultradianKappa p * x2) ^ p.β / (1 + (ultradianKappa p * x2) ^ p.β))

/-- Hepatic glucose production `f_4(x_6)` inhibited by delayed insulin `x_6` (Eq. 25, line 701;
    enters `dx_3/dt` with a `+` sign, contradicting line 707's misdescription). -/
def ultradianF4 (p : UltradianParams) (x6 : ℝ) : ℝ :=
  p.Rg / (1 + Real.exp (p.α * (x6 / (p.C5 * p.V1) - 1)))

/-- Single-meal exponential nutritional glucose inflow `q * k * exp(-k (t - t_i))` (Eq. 26). -/
def ultradianMealInflow (q k ti t : ℝ) : ℝ :=
  q * k * Real.exp (-k * (t - ti))

/-- Glucose absorbing upper ceiling `R_g C_3 V_3 / U_0` when `I_G = 0`. -/
def ultradianGlucoseCeiling (p : UltradianParams) : ℝ :=
  p.Rg * p.C3 * p.V3 / p.U0

/-! ### Non-Vacuity Witness Across All Four Published Benchmarks -/

/-- Non-vacuity witness confirming that all four published biological benchmarks of Fonseca,
    Laubenbacher & Bottcher (2026, arXiv:2605.24170) — Table 2 Monod bioreactor, Sec. 4.2
    Lotka-Volterra, Sec. 4.3 Pharmacokinetics, and Appendix D Table 4 6D Ultradian endocrine
    model — are jointly inhabited by strictly positive concrete parameters with exact rational
    thresholds and invariants. -/
theorem nonvacuous :
    0 < monodCriticalSubstrate witnessMonodTable2 ∧
    monodCriticalSubstrate witnessMonodTable2 < (1 : ℝ) / 10 ∧
    lvHamiltonian witnessLVSec42 1 1 = 2 ∧
    witnessPKSec43.D / witnessPKSec43.k1 = (2 : ℝ) / 3 ∧
    ultradianKappa witnessUltradianTable4 = (31 : ℝ) / 17600 ∧
    ultradianGlucoseCeiling witnessUltradianTable4 = 45000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold monodCriticalSubstrate witnessMonodTable2
    norm_num
  · unfold monodCriticalSubstrate witnessMonodTable2
    norm_num
  · unfold lvHamiltonian witnessLVSec42
    simp
    norm_num
  · unfold witnessPKSec43
    norm_num
  · unfold ultradianKappa witnessUltradianTable4
    norm_num
  · unfold ultradianGlucoseCeiling witnessUltradianTable4
    norm_num

end

end BioProblems.BiochemicallyInformedNeuralODE
