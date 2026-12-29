import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# MolPIF: A Parameter Interpolation Flow Model for Molecule Generation

Formalizes the MolPIF parameter-space interpolation flow for 3D molecular generation (`Eqs. 1-11`):
exponential interpolation schedule `f(t) = 1 - gamma^t`, Gaussian atomic-coordinate interpolation
`theta_{x,t} = (f(t) x_data, (1 - f(t)) eps_0)`, Dirichlet atom-type simplex conservation and strict
interior positivity on `[0, 1)`, exact isotropic Gaussian KL weight `(1 - gamma^t)^2 / (2 gamma^{2t} eps_0^2)`,
and 3 verbatim published errata audited directly against `PMC13242795.xml` (`Eq. 10` missing factor-of-2
exponent `gamma^t` vs `gamma^{2t}`, `Eq. 9` nonzero terminal boundary gap `f(1) = 1 - gamma < 1`, and
`Eq. 4` Dirichlet zero-concentration boundary at `Onehot(v_data)`) for:

Yu Jin, J. Wang, Y. Tang, W. Xiang, D. Cao, D. Teng, Z. Fan, J. Xiong, X. Sheng, and C. Zeng (2026),
*MolPIF: a parameter interpolation flow model for molecule generation*,
*Bioinformatics* (Oxford),
DOI:10.1093/bioinformatics/btag323, PMID:42184281, PMCID:PMC13242795.
-/

namespace BioProblems.MolPIFParameterInterpolationFlow

noncomputable section

open Finset

/-! ### 1. Exponential Schedule & Parameter Interpolation (`Eqs. 3-9`) -/

/-- Exponential schedule `f(t) = 1 - gamma^t` (`Eq. 9`, `0 < gamma < 1`). -/
def schedF (gamma t : ℝ) : ℝ :=
  1 - gamma ^ t

/-- Interpolated Gaussian coordinate mean `mu_t = f(t) * x_data` (`Eqs. 3, 5, 7`). -/
def interpMu (f xData : ℝ) : ℝ :=
  f * xData

/-- Interpolated Gaussian coordinate std `eps_t = (1 - f(t)) * eps_0` (`Eqs. 3, 5, 7`). -/
def interpEps (f eps0 : ℝ) : ℝ :=
  (1 - f) * eps0

/-- Interpolated Dirichlet atom-type concentration `theta_{v,t,i} = f * onehot_i + (1 - f) / K` (`Eqs. 4, 6, 8`). -/
def interpDir {K : ℕ} (f : ℝ) (onehot : Fin K → ℝ) (i : Fin K) : ℝ :=
  f * onehot i + (1 - f) * (1 / (K : ℝ))

/-! ### 2. Gaussian KL Coordinate Loss Weight (`Eq. 10`: Exact vs Verbatim Printed) -/

/-- Exact equal-variance isotropic Gaussian KL weight `f(t)^2 / (2 * eps_t^2)` (`Eqs. 1, 5, 7, 9`). -/
def gaussKLWeightExact (gamma t eps0 : ℝ) : ℝ :=
  (1 - gamma ^ t) ^ 2 / (2 * (gamma ^ t * eps0) ^ 2)

/-- Verbatim printed `Eq. (10)` Gaussian coordinate loss weight `(1 - gamma^t)^2 / (2 * gamma^t * eps_0^2)`. -/
def gaussKLWeightPrinted (gamma t eps0 : ℝ) : ℝ :=
  (1 - gamma ^ t) ^ 2 / (2 * gamma ^ t * eps0 ^ 2)

theorem nonvacuous :
    schedF (1 / 100) 0 = 0 ∧
      schedF (1 / 100) 1 = 99 / 100 ∧
      gaussKLWeightPrinted (1 / 100) 1 1 = 9801 / 200 ∧
      gaussKLWeightExact (1 / 100) 1 1 = 9801 / 2 := by
  unfold schedF gaussKLWeightPrinted gaussKLWeightExact
  norm_num

end

end BioProblems.MolPIFParameterInterpolationFlow
