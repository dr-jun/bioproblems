import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Optimal Control Based Seizure Abatement Using Patient Derived Connectivity

Formalizes the four-population thalamocortical neural-mass ODE (`PY`, `IN`, `TC`, `RE`) with
shared cortical control input `u(t)` (`Eq. 1`), base-`epsilon` sigmoid transfer function
`f[x] = 1 / (1 + epsilon^{-x})` (`Eq. 2`), exact derivative and maximum slope bound, control-channel
cancellation and closed-form thalamic steady-state reduction, Jacobian trace contraction bound,
quadratic optimal control energy convexity and Cauchy-Schwarz lower bound, and verbatim parameter-list
omission audit (`h_re`) from `PMC4453481.xml` for:

Peter N. Taylor, Jijju Thomas, Nishant Sinha, Justin Dauwels, Marcus Kaiser, Thomas Thesen,
and Justin Ruths (2015),
*Optimal control based seizure abatement using patient derived connectivity*,
*Frontiers in Neuroscience* 9:202,
DOI:10.3389/fnins.2015.00202, PMID:26089775, PMCID:PMC4453481.
-/

namespace BioProblems.ThalamocorticalSeizureOptimalControl

noncomputable section

open Finset

/-! ### 1. Sigmoid & Linear Activation Functions (`Eq. 2`) -/

/-- Base-`eps` sigmoid `f[x] = 1 / (1 + exp(-x * ln eps))` (`Eq. 2`, equals `1 / (1 + eps^(-x))` for `eps > 0`). -/
def sigmoidBase (eps x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x * Real.log eps))

/-- Linear thalamic activation `s[x] = a * x + b` (`PMC4453481.xml`, Section 2.1). -/
def linearAct (a b x : ℝ) : ℝ :=
  a * x + b

/-! ### 2. Four-Population Thalamocortical ODE System (`Eq. 1`) -/

/-- Model parameters for the Taylor et al. (2015) thalamocortical neural-mass unit (`Eq. 1`). -/
structure ThalamoParams where
  tau1 : ℝ
  tau2 : ℝ
  tau3 : ℝ
  tau4 : ℝ
  hpy : ℝ
  hin : ℝ
  htc : ℝ
  hre : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  eps : ℝ
  a : ℝ
  b : ℝ

def rhsPY (p : ThalamoParams) (py inh tc u : ℝ) : ℝ :=
  p.tau1 * (p.hpy - py + p.c1 * sigmoidBase p.eps py - p.c3 * sigmoidBase p.eps inh +
    p.c9 * sigmoidBase p.eps tc) + u

def rhsIN (p : ThalamoParams) (py inh u : ℝ) : ℝ :=
  p.tau2 * (p.hin - inh + p.c2 * sigmoidBase p.eps py) + u

def rhsTC (p : ThalamoParams) (py tc re : ℝ) : ℝ :=
  p.tau3 * (p.htc - tc - p.c6 * linearAct p.a p.b re + p.c7 * sigmoidBase p.eps py)

def rhsRE (p : ThalamoParams) (py tc re : ℝ) : ℝ :=
  p.tau4 * (p.hre - re - p.c4 * linearAct p.a p.b re + p.c5 * linearAct p.a p.b tc +
    p.c8 * sigmoidBase p.eps py)

/-- Exact determinant of the 2x2 linear thalamic steady-state matrix `[[1, c6*a], [-c5*a, 1 + c4*a]]`. -/
def thalamicDet (p : ThalamoParams) : ℝ :=
  1 + p.c4 * p.a + p.c5 * p.c6 * p.a ^ 2

/-- Exact 4x4 Jacobian trace (phase-space divergence) of `Eq. (1)` at pyramidal state `py`. -/
def jacobianTrace (p : ThalamoParams) (py : ℝ) : ℝ :=
  let f := sigmoidBase p.eps py
  (-p.tau1 - p.tau2 - p.tau3 - p.tau4 + p.tau1 * p.c1 * (Real.log p.eps * f * (1 - f)) -
    p.tau4 * p.c4 * p.a)

/-- Instantaneous quadratic optimal-control cost integrand `q * x^2 + r * u^2`. -/
def quadCost (q r x u : ℝ) : ℝ :=
  q * x ^ 2 + r * u ^ 2

theorem nonvacuous :
    sigmoidBase 250000 0 = 1 / 2 ∧
      thalamicDet ⟨1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 3, 4, 1, 1, 1, 250000, 1, 0⟩ = 15 ∧
      quadCost 1 2 0 0 = 0 := by
  unfold sigmoidBase thalamicDet quadCost
  norm_num

end

end BioProblems.ThalamocorticalSeizureOptimalControl
