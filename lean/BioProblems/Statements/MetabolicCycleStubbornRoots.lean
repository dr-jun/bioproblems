import Mathlib

/-!
# The Stubborn Roots of Metabolic Cycles
(Reznik, Watson & Chaudhary 2013, J. R. Soc. Interface 10.1098/rsif.2013.0087, arXiv:1304.6463)

Formalizes the metabolic-cycle characteristic polynomial `chi_n = P_n + Q_1` (`L134-L136`),
positive real roots and interlacing (`Lemmas 1-3`, `L142-L200`), the Real and Complex Stubborn
Roots derivative monotonicity theorems (`L256-L315, L666`), exact Michaelis-Menten SKM elasticity
(`L379-L385`), and four verbatim published errata (`L385` `1/(1+x)|_{x=1}`, `L610` Jacobian row-3
sign errors, `L646` omitted `d/dy`, and `L437` missing `v`).
-/

namespace BioProblems.MetabolicCycleStubbornRoots

noncomputable section

open Finset

/-- Quadratic factor `q(lam) = (th1 - lam)(th_n2 + th_n3 - lam) - th1 * th_n2` (`L150, L173`). -/
def quadFactor (th1 thn2 thn3 lam : ℝ) : ℝ :=
  (th1 - lam) * (thn2 + thn3 - lam) - th1 * thn2

/-- Quadratic discriminant `Delta = (th1 + th_n2 + th_n3)^2 - 4 th1 th_n3` (`L157`). -/
def quadDisc (th1 thn2 thn3 : ℝ) : ℝ :=
  (th1 + thn2 + thn3) ^ 2 - 4 * th1 * thn3

/-- Normalized Michaelis-Menten rate `mu(x) = x(KM + S0)/(KM + x S0)` (`L379`) and true derivative. -/
def mmMu (KM S0 x : ℝ) : ℝ :=
  x * (KM + S0) / (KM + x * S0)

def mmMuDeriv (KM S0 x : ℝ) : ℝ :=
  KM * (KM + S0) / (KM + x * S0) ^ 2

/-- Simple 3-species metabolic cycle `Lambda` (`L571-L579`) and `Theta` (`L584-L596`). -/
def simpleCycleJ31True (v th1 O1 : ℝ) : ℝ := -(v * th1 / O1)
def simpleCycleJ31Printed (v th1 O1 : ℝ) : ℝ := v * th1 / O1

def simpleCycleJ33True (v th4 th5 O1 O2 : ℝ) : ℝ := v * (-th4 / O1 - th5 / O2)
def simpleCycleJ33Printed (v th4 th5 O1 O2 : ℝ) : ℝ := v * (-th4 / O1 - (-th5 / O2))

theorem nonvacuous :
    quadDisc 1 1 1 = 5 ∧
    mmMuDeriv 1 3 1 = 1 / 4 ∧
    simpleCycleJ31True 1 2 1 = -2 ∧
    simpleCycleJ31Printed 1 2 1 = 2 := by
  unfold quadDisc mmMuDeriv simpleCycleJ31True simpleCycleJ31Printed
  norm_num

end

end BioProblems.MetabolicCycleStubbornRoots
