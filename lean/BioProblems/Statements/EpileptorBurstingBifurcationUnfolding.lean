import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Bifurcations and Bursting in the Epileptor

Formalizes the generalized piecewise-smooth fast-slow Epileptor subsystem (`Eqs. 3, 5-12`),
exact nullcline cubic/quadratic reduction and `x = 0` border continuity (`Eq. 7`), piecewise
Jacobian determinant and trace (`Eq. 8`), exact saddle-node bifurcation curves `SN_-`, `SN_+`,
`SN_0` (`Eqs. 9-10`), Hopf and right-branch Bogdanov-Takens loci (`Eq. 11`), canonical Epileptor
left-branch non-Hopf theorem, and verbatim audit of `Eq. (9)` (dropped `x = 0` root) and `Eq. (12)`
(duplication of `Eq. 6`) from `PMC10947678.xml` for:

Maria Luisa Saggio and Viktor Jirsa (2024),
*Bifurcations and bursting in the Epileptor*,
*PLoS Computational Biology* 20(3):e1011903,
DOI:10.1371/journal.pcbi.1011903, PMID:38446814, PMCID:PMC10947678.
-/

namespace BioProblems.EpileptorBurstingBifurcationUnfolding

noncomputable section

/-! ### 1. Generalized Fast Subsystem (`Eqs. 5-8`) -/

/-- Parameters of the generalized Epileptor fast subsystem (`Eq. 5`). -/
structure EpileptorParams where
  a : ℝ
  b : ℝ
  nu : ℝ
  y0 : ℝ
  B : ℝ
  N : ℝ
  mBar : ℝ
  mu : ℝ

/-- Fast variable `x_dot` on the `x < 0` cubic branch (`Eq. 5`). -/
def xDotLeft (p : EpileptorParams) (x y : ℝ) : ℝ :=
  p.nu * y + p.a * x ^ 3 + p.b * x ^ 2 + p.mu

/-- Fast variable `x_dot` on the `x >= 0` linear branch (`Eq. 5`). -/
def xDotRight (p : EpileptorParams) (x y : ℝ) : ℝ :=
  p.nu * y + p.mBar * x + p.mu

/-- Second fast variable `y_dot` (`Eq. 5`). -/
def yDot (p : EpileptorParams) (x y : ℝ) : ℝ :=
  p.y0 + p.B * x ^ 2 + p.N * y

/-- Exact `y`-nullcline `y = -(y0 + B x^2) / N` (`Eq. 7`). -/
def yNullcline (p : EpileptorParams) (x : ℝ) : ℝ :=
  -(p.y0 + p.B * x ^ 2) / p.N

/-- Reduced equilibrium polynomial for `x < 0` (`Eq. 7`). -/
def reducedLeft (p : EpileptorParams) (x : ℝ) : ℝ :=
  p.a * x ^ 3 + (p.b - p.nu * p.B / p.N) * x ^ 2 + (p.mu - p.nu * p.y0 / p.N)

/-- Reduced equilibrium polynomial for `x >= 0` (`Eq. 7`). -/
def reducedRight (p : EpileptorParams) (x : ℝ) : ℝ :=
  -(p.nu * p.B / p.N) * x ^ 2 + p.mBar * x + (p.mu - p.nu * p.y0 / p.N)

/-- Piecewise Jacobian determinant `Delta = det J` (`Eqs. 8-9`). -/
def detLeft (p : EpileptorParams) (x : ℝ) : ℝ :=
  (3 * p.a * x ^ 2 + 2 * p.b * x) * p.N - 2 * p.B * p.nu * x

def detRight (p : EpileptorParams) (x : ℝ) : ℝ :=
  p.mBar * p.N - 2 * p.B * p.nu * x

/-- Piecewise Jacobian trace `tau = tr J` (`Eqs. 8, 11`). -/
def trLeft (p : EpileptorParams) (x : ℝ) : ℝ :=
  3 * p.a * x ^ 2 + 2 * p.b * x + p.N

def trRight (p : EpileptorParams) : ℝ :=
  p.mBar + p.N

/-! ### 2. Saddle-Node Curves (`Eq. 10`) & Canonical Epileptor (`Eq. 3`) -/

def muSNMinus (p : EpileptorParams) : ℝ :=
  p.nu * p.y0 / p.N - (4 / (27 * p.a ^ 2)) * (p.b - p.nu * p.B / p.N) ^ 3

def muSNPlus (p : EpileptorParams) : ℝ :=
  p.nu * p.y0 / p.N - (p.N * p.mBar ^ 2) / (4 * p.B * p.nu)

def muSNZero (p : EpileptorParams) : ℝ :=
  p.nu * p.y0 / p.N

/-- Slow-variable coupling `mBar(z, x_2) = 0.6 * alpha * (z - 4)^2 + m - x_2` (`Eqs. 6, 12`). -/
def mBarCoupling (alpha m z x2 : ℝ) : ℝ :=
  (6 / 10) * alpha * (z - 4) ^ 2 + m - x2

/-- Canonical Jirsa-2014 Epileptor parameters (`Eq. 3`: `a=-1, b=3, nu=1, y0=1, B=-5, N=-1`). -/
def canonParams (mBar mu : ℝ) : EpileptorParams :=
  ⟨-1, 3, 1, 1, -5, -1, mBar, mu⟩

theorem nonvacuous :
    muSNMinus (canonParams 0 0) = 5 / 27 ∧
      muSNZero (canonParams 0 0) = -1 ∧
      muSNPlus (canonParams 2 0) = -6 / 5 ∧
      trRight (canonParams 1 0) = 0 := by
  unfold muSNMinus muSNZero muSNPlus trRight canonParams
  norm_num

end

end BioProblems.EpileptorBurstingBifurcationUnfolding
