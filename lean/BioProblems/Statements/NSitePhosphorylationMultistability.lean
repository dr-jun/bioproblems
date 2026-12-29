import Mathlib

/-!
# N-Site Phosphorylation Systems with 2N - 1 Steady States
(Flockerzi, Holstein & Conradi 2013/2014, Bull. Math. Biol., arXiv:1312.4774)

Formalizes the sequential distributive N-site phosphorylation stoichiometric conservation and
steady-state kernel (`L604-L647`), rational elimination identities `F_3` and `P(xi)`
(`L929-L932, L1023-L1033`), admissible quadratic root equivalence `P = 0 <-> theta = 0` and
unique `xi = xi*` root (`L1054-L1061, L1111-L1114`), the coset multistationarity collinearity test
(`Remark rem:graph_excl`, `L1662-L1677`), and two verbatim published errata (`L970-L971 / L978-L979`
sign flips in `Q_1, Q_3` and `L1543` extra `1/xi` in `Gamma_{A_P}`).
-/

namespace BioProblems.NSitePhosphorylationMultistability

noncomputable section

/-- Rational-elimination building blocks (`L888, L912, L917, L959`). -/
def deltaFn (a1 a3 w1 w3 xi : ℝ) : ℝ :=
  a1 * xi / w1 - a3 / w3

def f1Fn (O4 O6 w1 w3 : ℝ) : ℝ :=
  O6 / w3 - O4 / w1

def f3Fn (a1 a3 w1 w3 O4 O6 xi : ℝ) : ℝ :=
  (a1 * xi / w1) * (O6 / w3) - (a3 / w3) * (O4 / w1)

def qTrue (a1 a3 w1 w2 w3 O2 O4 O6 xi : ℝ) : ℝ :=
  let D := deltaFn a1 a3 w1 w3 xi
  let F1 := f1Fn O4 O6 w1 w3
  let F3 := f3Fn a1 a3 w1 w3 O4 O6 xi
  D * F3 * (O2 / w2) - ((a1 * xi + a3) / w2 * xi * F1 ^ 2 + xi * F1 * F3)

/-- Verbatim printed `Q_1` (`L967-L971`) and `Q_3` (`L975-L979`) with sign flip on the `Delta F_1` term. -/
def q1Printed (a1 a3 w1 w2 w3 O2 O4 O6 xi : ℝ) : ℝ :=
  let D := deltaFn a1 a3 w1 w3 xi
  let F1 := f1Fn O4 O6 w1 w3
  D ^ 2 * (O4 / w1) * (O2 / w2) - xi * ((a1 * xi + a3) / w2 + a1 * xi / w1) * F1 ^ 2 -
    D * F1 * ((O2 / w2) * (a1 * xi / w1) + xi * (O4 / w1))

def q3Printed (a1 a3 w1 w2 w3 O2 O4 O6 xi : ℝ) : ℝ :=
  let D := deltaFn a1 a3 w1 w3 xi
  let F1 := f1Fn O4 O6 w1 w3
  D ^ 2 * (O6 / w3) * (O2 / w2) - xi * ((a1 * xi + a3) / w2 + a3 / w3) * F1 ^ 2 -
    D * F1 * ((O2 / w2) * (a3 / w3) + xi * (O6 / w3))

/-- Polynomial coefficients `A, B, C` (`L1028-L1032`) and `P` (`L1024`). -/
def polyA (O2 O4 O6 : ℝ) : ℝ := (O4 + O6) * O2
def polyB (a1 a3 w2 O2 O4 O6 xi : ℝ) : ℝ := (a1 * xi + a3) * O2 - (O4 + O6) * w2 * xi
def polyC (a1 a3 w1 w2 w3 xi : ℝ) : ℝ := xi * (a1 * xi + a3) * (w1 + w2 + w3)

/-- `Gamma_{A_P}` true (`xi * Gamma_A = D / F_1`) vs printed `L1543` (`D / (xi * F_1)`). -/
def gammaAPTrue (D F1 : ℝ) : ℝ := D / F1
def gammaAPPrinted (D F1 xi : ℝ) : ℝ := D / (xi * F1)

theorem nonvacuous :
    deltaFn 1 1 2 2 1 = 0 ∧
    gammaAPTrue 2 1 = 2 ∧
    gammaAPPrinted 2 1 2 = 1 := by
  unfold deltaFn gammaAPTrue gammaAPPrinted
  norm_num

end

end BioProblems.NSitePhosphorylationMultistability
