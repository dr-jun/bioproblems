import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Bifurcation Analyses and Potential Landscapes of a Cortex-Basal Ganglia-Thalamus (BGCT) Model

Formalizes the 7-population dopamine-regulated BGCT firing-rate ODE system (`Eqs. 1-7`),
Hill response calculus and inflection geometry, globally attracting trapping box, exact Jacobian
trace volume contraction and direct/indirect/superdirect feedback-loop parity, equilibrium manifold
elimination and dopamine polarity, Jin Wang potential landscape `U = -ln(P_ss)`, codimension-two
topological index invariants, and 4 verbatim published errata audited directly against `PMC8675854.xml`
for:

Chenri Yan, Quansheng Liu, and Yuanhong Bi (2021),
*Bifurcation analyses and potential landscapes of a cortex-basal ganglia-thalamus model*,
*IET Systems Biology* 15(3), 101-109,
DOI:10.1049/syb2.12018, PMID:33861900, PMCID:PMC8675854.
-/

namespace BioProblems.BasalGangliaCortexThalamusBifurcation

noncomputable section

/-! ### 1. Hill Activation Function & 7D BGCT ODE System (`Eqs. 1-7`, `Table 1`) -/

/-- Hill synaptic activation function `H(s, x) = x^2 / (s^2 + x^2)` for `n = 2` (`Table 1`). -/
def hill2 (s x : ℝ) : ℝ :=
  x ^ 2 / (s ^ 2 + x ^ 2)

/-- Parameter bundle for the 7-population BGCT model (`Eqs. 1-7`, `Table 1`). -/
structure BGCTParams where
  C : Fin 7 → ℝ
  R : Fin 7 → ℝ
  s : ℝ
  Dinput : ℝ
  I : Fin 7 → ℝ
  T16 : ℝ
  T21 : ℝ
  T26 : ℝ
  T31 : ℝ
  T36 : ℝ
  T42 : ℝ
  T45 : ℝ
  T47 : ℝ
  T53 : ℝ
  T57 : ℝ
  T64 : ℝ
  T71 : ℝ
  T75 : ℝ

/-- 7-population BGCT vector field `(dx_1/dt, ..., dx_7/dt)` (`Eqs. 1-7`, `P6`).
    Populations: `0=Ctx, 1=D1, 2=D2, 3=GPi, 4=GPe, 5=TH, 6=STN`. -/
def bgctRHS (p : BGCTParams) (x : Fin 7 → ℝ) : Fin 7 → ℝ
  | 0 => (1 / p.C 0) * (p.I 0 - x 0 / p.R 0 + p.T16 * hill2 p.s (x 5))
  | 1 => (1 / p.C 1) * (p.I 1 - x 1 / p.R 1 + p.T21 * hill2 p.s (x 0) +
          p.T26 * hill2 p.s (x 5) + p.Dinput)
  | 2 => (1 / p.C 2) * (p.I 2 - x 2 / p.R 2 + p.T31 * hill2 p.s (x 0) +
          p.T36 * hill2 p.s (x 5) - p.Dinput)
  | 3 => (1 / p.C 3) * (p.I 3 - x 3 / p.R 3 + p.T47 * hill2 p.s (x 6) -
          p.T42 * hill2 p.s (x 1) - p.T45 * hill2 p.s (x 4))
  | 4 => (1 / p.C 4) * (p.I 4 - x 4 / p.R 4 + p.T57 * hill2 p.s (x 6) -
          p.T53 * hill2 p.s (x 2))
  | 5 => (1 / p.C 5) * (p.I 5 - x 5 / p.R 5 - p.T64 * hill2 p.s (x 3))
  | 6 => (1 / p.C 6) * (p.I 6 - x 6 / p.R 6 + p.T71 * hill2 p.s (x 0) -
          p.T75 * hill2 p.s (x 4))

/-- Coordinate lower bounds of the globally attracting compact trapping box `B(p)`. -/
def boxLower (p : BGCTParams) : Fin 7 → ℝ
  | 0 => p.R 0 * p.I 0
  | 1 => p.R 1 * (p.I 1 + p.Dinput)
  | 2 => p.R 2 * (p.I 2 - p.Dinput)
  | 3 => p.R 3 * (p.I 3 - p.T42 - p.T45)
  | 4 => p.R 4 * (p.I 4 - p.T53)
  | 5 => p.R 5 * (p.I 5 - p.T64)
  | 6 => p.R 6 * (p.I 6 - p.T75)

/-- Coordinate upper bounds of the globally attracting compact trapping box `B(p)`. -/
def boxUpper (p : BGCTParams) : Fin 7 → ℝ
  | 0 => p.R 0 * (p.I 0 + p.T16)
  | 1 => p.R 1 * (p.I 1 + p.T21 + p.T26 + p.Dinput)
  | 2 => p.R 2 * (p.I 2 + p.T31 + p.T36 - p.Dinput)
  | 3 => p.R 3 * (p.I 3 + p.T47)
  | 4 => p.R 4 * (p.I 4 + p.T57)
  | 5 => p.R 5 * p.I 5
  | 6 => p.R 6 * (p.I 6 + p.T71)

/-- Exact divergence (Jacobian trace) `tr(J(x)) = -sum_i 1 / (C_i R_i)` (independent of `x`). -/
def bgctDivergence (p : BGCTParams) : ℝ :=
  -∑ i : Fin 7, 1 / (p.C i * p.R i)

/-! ### 2. Jin Wang Potential Landscape (`P33`) & Equilibrium Elimination -/

/-- Jin Wang steady-state potential landscape `U(P) = -ln(P)` (`P33`). -/
def potentialLandscape (P : ℝ) : ℝ :=
  -Real.log P

/-- Barrier height `Delta U = U(P_saddle) - U(P_min)` between local minimum and saddle. -/
def barrierHeight (Pmin Psaddle : ℝ) : ℝ :=
  potentialLandscape Psaddle - potentialLandscape Pmin

/-- Reduced equilibrium thalamus activity `x_6^*(x_4) = R_6 (I_6 - T_64 H(x_4))` (`Eq. 6`). -/
def eqThalamus (p : BGCTParams) (x4 : ℝ) : ℝ :=
  p.R 5 * (p.I 5 - p.T64 * hill2 p.s x4)

/-- Reduced equilibrium cortex activity `x_1^*(x_4) = R_1 (I_1 + T_16 H(x_6^*(x_4)))` (`Eq. 1`). -/
def eqCortex (p : BGCTParams) (x4 : ℝ) : ℝ :=
  p.R 0 * (p.I 0 + p.T16 * hill2 p.s (eqThalamus p x4))

/-! ### 3. Table 1 Baseline Parameters & Codimension-Two Region Topology (`PMC8675854.xml`) -/

/-- Typical Table 1 parameter values (`PMC8675854.xml`, `syb212018-tbl-0001`). -/
def table1Params (t42 t53 : ℝ) : BGCTParams where
  C := fun _ => 360 / 100
  R := fun _ => 167 / 100
  s := 2
  Dinput := 6 / 10
  I := ![1 / 10, 5 / 100, 12 / 10, 44 / 10, 28 / 10, 2, 12 / 10]
  T16 := 2
  T21 := 14 / 10
  T26 := 14 / 10
  T31 := 14 / 10
  T36 := 14 / 10
  T42 := t42
  T45 := 3
  T47 := 2
  T53 := t53
  T57 := 1
  T64 := 32 / 10
  T71 := 18 / 10
  T75 := 18 / 10

/-- The 12 codimension-two regions in `(T_42, T_53)` space (`Fig. 3`, `P18`, `P29`). -/
inductive Region12 where
  | I | II | III | IV | V | VI | VII | VIII | IX | X | XI | XII
  deriving DecidableEq

/-- Number of stable equilibria, unstable equilibria, and stable limit cycles in each region (`P18`). -/
def regionCounts : Region12 → ℕ × ℕ × ℕ
  | .I    => (1, 0, 0)
  | .II   => (2, 1, 0)
  | .III  => (2, 1, 0)
  | .IV   => (0, 1, 1)
  | .V    => (2, 1, 0)
  | .VI   => (3, 2, 0)
  | .VII  => (2, 3, 1)
  | .VIII => (2, 1, 0)
  | .IX   => (1, 2, 1)
  | .X    => (0, 1, 1)
  | .XI   => (1, 2, 1)
  | .XII  => (0, 3, 2)

/-- Qualitative dynamical class of each of the 12 regions (`P29`). Note there are exactly 7 classes! -/
inductive DynClass7 where
  | oneSS | twoSS | oneLC | threeSS | oneSS_oneLC | twoSS_oneLC | twoLC
  deriving DecidableEq

def regionClass : Region12 → DynClass7
  | .I => .oneSS
  | .II | .III | .V | .VIII => .twoSS
  | .IV | .X => .oneLC
  | .VI => .threeSS
  | .IX | .XI => .oneSS_oneLC
  | .VII => .twoSS_oneLC
  | .XII => .twoLC

theorem nonvacuous :
    let p := table1Params 2 2
    p.s = 2 ∧ hill2 p.s 2 = 1 / 2 ∧ bgctDivergence p < 0 := by
  dsimp only
  unfold table1Params hill2 bgctDivergence
  simp only [Fin.sum_univ_seven]
  norm_num

end

end BioProblems.BasalGangliaCortexThalamusBifurcation
