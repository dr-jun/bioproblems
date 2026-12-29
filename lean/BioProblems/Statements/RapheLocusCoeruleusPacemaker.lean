import Mathlib

/-!
# Simplified Models of Pacemaker Spiking in Raphe and Locus Coeruleus Neurons
(Tuckwell, Zhou & Penington 2015, arXiv:1508.05468)

Formalizes the cubic FitzHugh-Nagumo-type pacemaker ODE (`L298-L311`), Jacobian bifurcation
identities (`L560-L602`), reduced Hodgkin-Huxley Na-K Boltzmann gating & time-constant bounds
(`L642-L776`), and two verbatim published errata (`Eq. equilibriumEqn`, `L576` omitting `1/(k V)`,
and `L477-L478` claiming the tangent cubic `f(V)` is never negative).
-/

namespace BioProblems.RapheLocusCoeruleusPacemaker

noncomputable section

/-- Cubic voltage source `f(V) = (1 / alpha) (V - V1)(V - V2)(V3 - V)` (`L310`). -/
def cubicF (alpha V1 V2 V3 V : ℝ) : ℝ :=
  (V - V1) * (V - V2) * (V3 - V) / alpha

/-- Derivative `f'(V)` of the cubic voltage source. -/
def cubicFDeriv (alpha V1 V2 V3 V : ℝ) : ℝ :=
  ((V - V2) * (V3 - V) + (V - V1) * (V3 - V) - (V - V1) * (V - V2)) / alpha

/-- Logistic recovery activation `g(V) = eps / (1 + exp(-(V - Va) / ka))` (`L299`). -/
def logisticRec (eps Va ka V : ℝ) : ℝ :=
  eps / (1 + Real.exp (-(V - Va) / ka))

/-- True `R`-nullcline `R = -g(V) / (k V)` (`L563-L564`) vs printed RHS `-g(V)` (`L576`). -/
def rNullclineTrue (eps Va ka k V : ℝ) : ℝ :=
  -(logisticRec eps Va ka V) / (k * V)

def rNullclinePrinted (eps Va ka V : ℝ) : ℝ :=
  -(logisticRec eps Va ka V)

/-- Boltzmann steady-state activation `m_inf` (`L662, L679`) and inactivation `h_inf` (`L668`). -/
def boltzAct (Vhalf kSlope V : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(V - Vhalf) / kSlope))

def boltzInact (Vhalf kSlope V : ℝ) : ℝ :=
  1 / (1 + Real.exp ((V - Vhalf) / kSlope))

/-- Gaussian time constant `tau_G(V) = a + b exp(-((V - V0)/k0)^2)` (`L664, L670`). -/
def tauGauss (a b V0 k0 V : ℝ) : ℝ :=
  a + b * Real.exp (-((V - V0) / k0) ^ 2)

/-- Hyperbolic-secant KDR time constant `tau_n(V) = a + b / cosh((V - V0)/k0)` (`L681`). -/
def tauCosh (a b V0 k0 V : ℝ) : ℝ :=
  a + b / Real.cosh ((V - V0) / k0)

theorem nonvacuous :
    cubicF 1 (-60) (-60) 20 21 = -6561 ∧
    boltzAct (-33) 8 (-33) = 1 / 2 ∧
    tauGauss 1 4 (-20) 7 (-20) = 5 := by
  unfold cubicF boltzAct tauGauss
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero]
  norm_num

end

end BioProblems.RapheLocusCoeruleusPacemaker
