import Mathlib

/-!
# Bifurcation of Spiking Oscillations from a Center in Resonate-and-Fire Neurons

Formal specification for Makarenkov, Bezaire, and Hasselmo (2025),
arXiv:2510.13156 (q-bio.NC, math.DS).
Encodes the linearized resonate-and-fire fundamental matrix Omega(t) (L213, L965-L972),
Theorem neuronthm orbital asymptotic stability via the Floquet multiplier rho0 (L278-L291),
the Poincare map discriminant identity Eq. (lastin) (L500-L501), the single-impact
condition (condition2) (L279, L600), and the published L972 erratum in entry (2,2) of
Omega''(T0).
-/

namespace BioProblems.ResonateAndFireCenterBifurcation

/-- Parameters of the linearized center and reset-bifurcation normal form. -/
structure RFParams where
  k1 : ℝ
  k2 : ℝ
  a0 : ℝ
  b0 : ℝ
  hbar : ℝ
  hk_neg : k1 * k2 < 0
  ha0 : a0 ≠ 0
  hhbar : hbar ≠ 0

/-- Angular frequency omega = sqrt(-k1 * k2) > 0 of the unperturbed center (L213). -/
noncomputable def omega (p : RFParams) : ℝ :=
  Real.sqrt (-p.k1 * p.k2)

/-- Fundamental matrix entries of Omega(t) (L213). -/
noncomputable def omegaMat (p : RFParams) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (omega p * t), (p.k1 / omega p) * Real.sin (omega p * t);
     (p.k2 / omega p) * Real.sin (omega p * t), Real.cos (omega p * t)]

/-- Nontrivial Floquet multiplier rho0 of the bifurcating spiking oscillation (L288). -/
noncomputable def floquetMultiplier (a0 b0 hbar : ℝ) : ℝ :=
  (hbar ^ 2 + b0 / a0 ^ 2) / (hbar ^ 2 - b0 / a0 ^ 2)

/-- Single-impact threshold expression from Condition (condition2) (L279). -/
noncomputable def singleImpactExpr (a0 b0 hbar : ℝ) : ℝ :=
  (3 * hbar ^ 2 + b0 / a0 ^ 2) / (2 * hbar)

/-- Statement 1: Fundamental matrix Omega(t) has unit determinant, exact initial data,
    and satisfies Omega''(t) = -omega^2 * Omega(t), giving Omega''(2*pi/omega) = -omega^2 * I. -/
def StatementFundamentalMatrix : Prop :=
  ∀ (p : RFParams) (t : ℝ),
    0 < omega p ∧
    (omegaMat p t).det = 1 ∧
    omegaMat p 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (deriv (fun s => omegaMat p s 0 0) 0 = 0 ∧
     deriv (fun s => omegaMat p s 0 1) 0 = p.k1 ∧
     deriv (fun s => omegaMat p s 1 0) 0 = p.k2 ∧
     deriv (fun s => omegaMat p s 1 1) 0 = 0) ∧
    (deriv (deriv (fun s => omegaMat p s 0 0)) (2 * Real.pi / omega p) = -(omega p) ^ 2 ∧
     deriv (deriv (fun s => omegaMat p s 0 1)) (2 * Real.pi / omega p) = 0 ∧
     deriv (deriv (fun s => omegaMat p s 1 0)) (2 * Real.pi / omega p) = 0 ∧
     deriv (deriv (fun s => omegaMat p s 1 1)) (2 * Real.pi / omega p) = -(omega p) ^ 2)

/-- Statement 2: Theorem neuronthm (L278-L291) orbital asymptotic stability:
    b0 < 0 implies |rho0| < 1; conversely b0 > 0 with hbar^2 != b0/a0^2 implies |rho0| > 1. -/
def StatementFloquetStability : Prop :=
  (∀ a0 b0 hbar : ℝ, a0 ≠ 0 → hbar ≠ 0 → b0 < 0 →
    |floquetMultiplier a0 b0 hbar| < 1) ∧
  (∀ a0 b0 hbar : ℝ, a0 ≠ 0 → hbar ≠ 0 → 0 < b0 → hbar ^ 2 ≠ b0 / a0 ^ 2 →
    1 < |floquetMultiplier a0 b0 hbar|)

/-- Statement 3: Discriminant identity Eq. (lastin) (L500-L501) and parameter inversion. -/
def StatementPoincareDiscriminant : Prop :=
  ∀ a0 b0 hbar : ℝ, a0 ≠ 0 → hbar ≠ 0 → b0 < 0 →
    (hbar ^ 2 + b0 / a0 ^ 2) ^ 2 - 4 * b0 * hbar ^ 2 / a0 ^ 2 =
      (hbar ^ 2 - b0 / a0 ^ 2) ^ 2 ∧
    0 < (hbar ^ 2 - b0 / a0 ^ 2) ^ 2 ∧
    floquetMultiplier a0 b0 hbar + 1 ≠ 0 ∧
    b0 = a0 ^ 2 * hbar ^ 2 * (floquetMultiplier a0 b0 hbar - 1) /
      (floquetMultiplier a0 b0 hbar + 1)

/-- Statement 4: Single-impact equivalence (condition2, L279) and concrete stable witness. -/
def StatementSingleImpactCondition : Prop :=
  (∀ a0 b0 hbar : ℝ, a0 ≠ 0 → 0 < hbar →
    (singleImpactExpr a0 b0 hbar < 0 ↔ 3 * a0 ^ 2 * hbar ^ 2 + b0 < 0)) ∧
  (|floquetMultiplier 1 (-1) (1 / 2)| = 3 / 5 ∧
   |floquetMultiplier 1 (-1) (1 / 2)| < 1 ∧
   singleImpactExpr 1 (-1) (1 / 2) = -1 / 4 ∧
   singleImpactExpr 1 (-1) (1 / 2) < 0)

/-- Statement 5: Published L972 erratum in entry (2,2) of Omega''(T0):
    the printed entry -omega disagrees with the true entry -omega^2 for every omega > 0, omega != 1. -/
def StatementPublishedErratumL972 : Prop :=
  ∀ p : RFParams, omega p ≠ 1 →
    let trueEntry := deriv (deriv (fun s => omegaMat p s 1 1)) (2 * Real.pi / omega p)
    let printedEntry := -(omega p)
    trueEntry = -(omega p) ^ 2 ∧
    printedEntry - trueEntry = omega p * (omega p - 1) ∧
    printedEntry ≠ trueEntry

theorem nonvacuous : ∃ p : RFParams, omega p = 2 ∧ p.b0 < 0 := by
  refine ⟨⟨1, -4, 1, -1, 1 / 2, by norm_num, by norm_num, by norm_num⟩, ?_, by norm_num⟩
  unfold omega
  norm_num

end BioProblems.ResonateAndFireCenterBifurcation
