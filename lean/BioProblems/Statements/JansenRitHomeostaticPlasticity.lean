import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Multi-Frequency Whole-Brain Jansen-Rit Neural Mass Model with Homeostatic Inhibitory Plasticity:
# Exact Equilibrium Invariance, 7D Jacobian Cancellation, and Published Equation Audits

Formalizes and audits Coronel-Oliveros et al. (2026), *PLOS Computational Biology*
(DOI: 10.1371/journal.pcbi.1013463, PMC13183287), Section 4.4 and Table 2.

Main theorems proved in `BioProblems.Proofs.JansenRitHomeostaticPlasticity`:
1. Sigmoid firing-rate bounds `0 < S(v) < zmax`, exact derivative `S'(v) = r S(v) (1 - S(v)/zmax)`,
   strict monotonicity, maximal slope `r zmax / 4` uniquely at `v = vth`, and exact closed-form
   inverse `vStar(rho)` (with `vStar(2.5) = 6 mV` at Table 2 default `rho = zmax/2`).
2. Alpha-function PSP kernel `h(t) = A a t exp(-a t)` satisfies the exact 2nd-order ODE
   `h'' + 2 a h' + a^2 h = 0`, initial conditions `h(0) = 0, h'(0) = A a`, and unique peak `t = 1/a`.
3. Table 2 exact DC gain invariance (`A_alpha/a_alpha = A_gamma/a_gamma = 13/400`,
   `B_alpha/b_alpha = B_gamma/b_gamma = 11/25`) implies exact `r_alpha`-invariance of all
   single-node equilibria under the corrected convex combination `r_alpha x^alpha + (1 - r_alpha) x^gamma`.
4. Published Erratum Audit 1 (Formulas 10-12): the paper prints a minus sign
   `x_k(t) = r_alpha x_k^alpha(t) - (1 - r_alpha) x_k^gamma(t)` instead of `+`, causing exact
   total steady-state cancellation `x_k = 0` at default `r_alpha = 1/2` and sign inversion at `r_alpha = 0`.
5. Published Erratum Audit 2 (Formula 7): the paper places the long-range coupling term
   `K C sum M_{ij} S(...)` outside `A^alpha a^alpha (...)`, breaking units and attenuating
   steady-state gamma-band coupling relative to alpha-band by `(a_alpha / a_gamma)^2 = 4/121` (30.25x).
6. Exact homeostatic ISP equilibrium classification: impossibility outside `(0, zmax)`, exact
   input-independent `x0* = (A/a) rho`, exact affine adaptation law `C4*(p, rho)` with strictly
   positive slope `dC4*/dp > 0`, and transcritical feasibility threshold `p > p_crit(rho)`.
7. Exact 7x7 single-node Jacobian determinant on the interior homeostatic branch:
   `det(J7) = -B a^4 b s0 zinh^2 (C4 - C4_min) / (C tau)`, completely independent of
   `A, C1, C2, C3, s1, s2`, proving `det(J7) < 0` unconditionally for `C4 > C4_min` (so no
   saddle-node bifurcation can ever occur along the interior homeostatic branch; zero eigenvalue
   occurs iff `C4 = C4_min`).
-/

namespace BioProblems.JansenRitHomeostaticPlasticity

noncomputable section

/-- Parameters for a single-node Jansen-Rit neural mass with soft-bound ISP (beta = 1). -/
structure JansenRitISPParams where
  A : ℝ
  a : ℝ
  B : ℝ
  b : ℝ
  zmax : ℝ
  r : ℝ
  vth : ℝ
  C : ℝ
  C1 : ℝ
  C2 : ℝ
  C3 : ℝ
  C4min : ℝ
  tau : ℝ
  rho : ℝ
  p_in : ℝ
  hA : 0 < A
  ha : 0 < a
  hB : 0 < B
  hb : 0 < b
  hzmax : 0 < zmax
  hr : 0 < r
  hC : 0 < C
  htau : 0 < tau

/-- Table 2 alpha-subpopulation parameters of Coronel-Oliveros et al. (2026). -/
def table2AlphaParams (rho p_in C4min : ℝ) : JansenRitISPParams where
  A := 39 / 10
  a := 120
  B := 264 / 10
  b := 60
  zmax := 5
  r := 56 / 100
  vth := 6
  C := 135
  C1 := 135
  C2 := 108
  C3 := 135 / 4
  C4min := C4min
  tau := 2
  rho := rho
  p_in := p_in
  hA := by norm_num
  ha := by norm_num
  hB := by norm_num
  hb := by norm_num
  hzmax := by norm_num
  hr := by norm_num
  hC := by norm_num
  htau := by norm_num

/-- Sigmoid firing-rate transfer function S(v) = zmax / (1 + exp(-r (v - vth))). -/
def sigmoid (zmax r vth v : ℝ) : ℝ :=
  zmax / (1 + Real.exp (-r * (v - vth)))

/-- Inverse sigmoid setpoint v*(rho) = vth - (1 / r) log (zmax / rho - 1). -/
def vStar (zmax r vth rho : ℝ) : ℝ :=
  vth - (1 / r) * Real.log (zmax / rho - 1)

/-- Alpha-function PSP impulse response kernel h(t) = A a t exp(-a t). -/
def pspKernel (A a t : ℝ) : ℝ :=
  A * a * t * Real.exp (-a * t)

/-- Corrected convex multi-frequency readout x = r_alpha x_alpha + (1 - r_alpha) x_gamma. -/
def convexReadout (r_alpha x_alpha x_gamma : ℝ) : ℝ :=
  r_alpha * x_alpha + (1 - r_alpha) * x_gamma

/-- Published (erroneous) minus-sign readout x = r_alpha x_alpha - (1 - r_alpha) x_gamma
    from Section 4.4 Formulas 10-12 of PMC13183287. -/
def printedReadout (r_alpha x_alpha x_gamma : ℝ) : ℝ :=
  r_alpha * x_alpha - (1 - r_alpha) * x_gamma

/-- Single-node 7D Jansen-Rit + soft-bound ISP (beta = 1) equilibrium predicate. -/
def IsSingleNodeISPEquilibrium (P : JansenRitISPParams)
    (x0 y0 x1 y1 x2 y2 c4 : ℝ) : Prop :=
  y0 = 0 ∧
  P.A * P.a * sigmoid P.zmax P.r P.vth (x1 - x2) - 2 * P.a * y0 - P.a ^ 2 * x0 = 0 ∧
  y1 = 0 ∧
  P.A * P.a * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * x0))
    - 2 * P.a * y1 - P.a ^ 2 * x1 = 0 ∧
  y2 = 0 ∧
  P.B * P.b * (c4 * sigmoid P.zmax P.r P.vth (P.C3 * x0))
    - 2 * P.b * y2 - P.b ^ 2 * x2 = 0 ∧
  sigmoid P.zmax P.r P.vth (P.C3 * x0) *
    (sigmoid P.zmax P.r P.vth (x1 - x2) - P.rho) *
    (c4 / P.C - P.C4min / P.C) = 0

/-- Closed-form adapted homeostatic inhibitory weight C4*(p_in, rho). -/
def C4Star (P : JansenRitISPParams) : ℝ :=
  let x0s := (P.A / P.a) * P.rho
  let vs := vStar P.zmax P.r P.vth P.rho
  let x1s := (P.A / P.a) * (P.p_in + P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * x0s))
  (x1s - vs) / ((P.B / P.b) * sigmoid P.zmax P.r P.vth (P.C3 * x0s))

/-- Critical external input p_crit(rho) at which C4*(p_in, rho) = C4min. -/
def pCrit (P : JansenRitISPParams) : ℝ :=
  let x0s := (P.A / P.a) * P.rho
  let vs := vStar P.zmax P.r P.vth P.rho
  (P.a / P.A) * (vs + (P.B / P.b) * P.C4min * sigmoid P.zmax P.r P.vth (P.C3 * x0s))
    - P.C2 * sigmoid P.zmax P.r P.vth (P.C1 * x0s)

/-- Exact 7x7 Jacobian matrix J7 of the 7D single-node Jansen-Rit + ISP ODE
    at an interior homeostatic equilibrium (where S(v*) = rho).
    State order: (x0, y0, x1, y1, x2, y2, c4). -/
def jacobian7D (A a B b C1 C2 C3 C c4 c4min tau s0 s1 s2 zinh : ℝ) :
    Matrix (Fin 7) (Fin 7) ℝ :=
  let g := zinh * s0 * (c4 - c4min) / (tau * C)
  !![0, 1, 0, 0, 0, 0, 0;
     -(a ^ 2), -2 * a, A * a * s0, 0, -(A * a * s0), 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     A * a * C1 * C2 * s1, 0, -(a ^ 2), -2 * a, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     B * b * c4 * C3 * s2, 0, 0, 0, -(b ^ 2), -2 * b, B * b * zinh;
     0, 0, g, 0, -g, 0, 0]

/-- Non-vacuity witness: Table 2 alpha parameters with default rho = 5/2 Hz give
    v*(5/2) = 6 mV, S(6) = 5/2, and exact DC gains 13/400 and 11/25. -/
theorem nonvacuous :
    let P := table2AlphaParams (5 / 2) 220 0
    vStar P.zmax P.r P.vth P.rho = 6 ∧
    sigmoid P.zmax P.r P.vth 6 = 5 / 2 ∧
    P.A / P.a = 13 / 400 ∧
    P.B / P.b = 11 / 25 := by
  dsimp only [table2AlphaParams, vStar, sigmoid]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (5 : ℝ) / (5 / 2) - 1 = 1 := by norm_num
    rw [h1, Real.log_one]
    ring
  · have h2 : -(56 / 100 : ℝ) * (6 - 6) = 0 := by ring
    rw [h2, Real.exp_zero]
    norm_num
  · norm_num
  · norm_num

end

end BioProblems.JansenRitHomeostaticPlasticity
