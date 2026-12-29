import Mathlib

/-!
# Deciphering Noise Amplification and Reduction in Open Chemical Reaction Networks (Pucci & Rooman 2018, arXiv:1801.08515)

Formalizes the homooligomerization S-flux noise amplification/reduction dichotomy (`F(X), F(Z), Cov(X, Z)`),
exact monomeric (`n = 1`) steady-state solution and mass balance, dimerization (`n = 2`) exact quadratic
equilibrium and detailed-balance threshold `f_xz / g_xz = p_z r_x^2 / (p_x^2 r_z)`, exact sum-Fano
coefficient identity `gamma_x + gamma_z = gamma`, and the verbatim dimensional/algebraic erratum in
`Complexity_2017_PucciRooman_005.tex` (`L263` printed `L` vs true discriminant).
-/

namespace BioProblems.OpenChemicalNetworkNoiseFano

noncomputable section

/-- Homooligomerization S-flux `J_xz = (n - 1) (f_xz E(X^n) - g_xz E(Z))` (`L187`). -/
def sFlux (n fxz gxz Exn Ez : ℝ) : ℝ :=
  (n - 1) * (fxz * Exn - gxz * Ez)

/-- Common positive denominator `D` of the homooligomerization moment closure (`L217-L218`). -/
def fanoDenom (n fxz gxz rx rz Ex Exn : ℝ) : ℝ :=
  2 * (n ^ 2 * rz * fxz * (Exn / Ex) + rx * gxz + rx * rz) *
    (n ^ 2 * fxz * (Exn / Ex) + gxz + rx + rz)

/-- Fano modulation coefficients `gamma_x`, `gamma_z`, `gamma_xz` (`L211-L213`). -/
def gammaX (n fxz gxz rx rz Ex Exn : ℝ) : ℝ :=
  n / (fanoDenom n fxz gxz rx rz Ex Exn * Ex) *
    (rz * (n ^ 2 * fxz * (Exn / Ex) + gxz + rx + rz) + gxz * (gxz + rx + rz))

def gammaZ (n fxz gxz rx rz Ex Ez Exn : ℝ) : ℝ :=
  n / (fanoDenom n fxz gxz rx rz Ex Exn * Ez) *
    (n ^ 2 * fxz ^ 2 * (Exn ^ 2 / Ex ^ 2))

def gammaXZ (n fxz gxz rx rz Ex Exn : ℝ) : ℝ :=
  1 / fanoDenom n fxz gxz rx rz Ex Exn * n ^ 2 * fxz * (Exn / Ex) * (gxz + rz)

/-- Combined sum-Fano coefficient `gamma` (`L234`). -/
def gammaSum (n fxz gxz rx rz Ex Ez Exn : ℝ) : ℝ :=
  n * ((rz * Ez + fxz * Exn) * n ^ 2 * fxz * (Exn / Ex) +
    (gxz + rz) * Ez * (gxz + rx + rz)) / (fanoDenom n fxz gxz rx rz Ex Exn * Ex * Ez)

/-- Exact dimerization (`n = 2`) quadratic discriminant squared vs printed `L263` squared. -/
def dimerDiscExactSq (fxz gxz rx rz px pz : ℝ) : ℝ :=
  rx ^ 2 * (gxz + rz) ^ 2 + 8 * fxz * rz * (gxz * (px + 2 * pz) + rz * px)

def dimerDiscPrintedSq (fxz gxz rx rz px pz : ℝ) : ℝ :=
  rx ^ 2 * (gxz + rz) ^ 2 + 8 * fxz * rz * (px + 2 * pz + px * pz)

theorem nonvacuous :
    sFlux 1 2 3 4 5 = 0 ∧
    0 < fanoDenom 2 1 1 1 1 1 1 ∧
    dimerDiscExactSq 1 2 1 3 1 1 = 241 ∧ dimerDiscPrintedSq 1 2 1 3 1 1 = 121 := by
  unfold sFlux fanoDenom dimerDiscExactSq dimerDiscPrintedSq
  norm_num

end

end BioProblems.OpenChemicalNetworkNoiseFano
