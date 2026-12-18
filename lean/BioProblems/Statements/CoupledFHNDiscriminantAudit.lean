import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Exact Discriminant Variety, Symmetry-Orbit Decomposition, and Figure 2 Stability Audit
# for Three All-to-All Electrically Coupled FitzHugh-Nagumo Neurons

Formalizes and audits Hanan, Mehta, Moroz & Pouryahya (2010), *arXiv:1001.5420* (Eq. 1 & Fig. 2):
  dx_i / dt = x_i - x_i^3 / 3 - y_i + g * sum_{j=1}^3 (x_i - x_j)
  dy_i / dt = eps * (x_i + a - b * y_i)     (i = 1, 2, 3),
for a = 0, b > 1 (c = 1 - 1/b > 0; paper Fig. 2 sets a = 0, b = 2, c = 1/2, 0 < eps <= 1/10).

Main theorems proved in `BioProblems.Proofs.CoupledFHNDiscriminantAudit`:
1. Complete symmetry-orbit classification of all equilibria into:
   - Orbit 1 (synchronous, 3 states): x1 = x2 = x3 with x = 0 or x^2 = 3 c.
   - Orbit 2 (3-distinct, 6 states): x1 + x2 + x3 = 0 with {x1, x2, x3} = {0, ± sqrt(3(c + 3 g))},
     existing iff g > -c/3 (at b = 2: g > -1/6 = mu_11).
   - Orbit 3 (2-equal, x_i = x_j = u != w = x_k): g w = (c + g) u - u^3/3 and t = u^2 solves the
     reduced cubic P(c, g, t) = t^3 - (6 c + 9 g) t^2 + (9 c^2 + 27 c g + 27 g^2) t - 27 g^2 (c + 3 g) = 0.
2. Exact closed-form radical Discriminant Variety over Q(sqrt(3)):
   disc_t(P) = 729 g^2 (c^2 + 6 c g - 6 sqrt(3) g^2)(c^2 + 6 c g + 6 sqrt(3) g^2).
   Since c^2 + 6 c g + 6 sqrt(3) g^2 > 0 for all g, the exact non-zero discriminant roots are
   g_- = c (sqrt(3) - sqrt(3 + 2 sqrt(3))) / 6 and g_+ = c (sqrt(3) + sqrt(3 + 2 sqrt(3))) / 6,
   recovering Fig. 2's numerical thresholds mu_16 ≈ -0.067534 and mu_26 ≈ +0.356209 in closed form,
   together with mu_11 = -1/6 (P(t=0) = 0) and mu_22 = 1/3 (P(t=3/2) = 0).
3. Exact 6x6 Jacobian Schur-complement identity det(J_6D) = -(b eps)^3 det(M), exact synchronous
   longitudinal/transverse 2x2 block spectra (proving transverse Hopf at g_Hopf = 1/6 + 2 eps / 3),
   exact Case 2 determinant det(J_case2) = -b^3 eps^3 (2 c + 6 g)^3? (at b = 2: -4 eps^3 (6 g + 1)^3 < 0
   unconditionally for all g > -1/6, eps > 0), and exact Case 3 antisymmetric 2x2 decoupling.
4. Published Figure 2 Stability Refutation at g = 8/25 = 0.32 in (mu_21, mu_22):
   Figure 2 claims 14 of the 27 steady states are stable on (0.31366, 1/3). We prove rigorously
   that all 3 positive roots of P(1/2, 8/25, t) lie in (0, 1), (3/2, 8/5), and (3, 4), and that
   1 (sync0) + 6 (case2) + 6 (case3 t0) + 6 (case3 t1) = 19 of the 27 states are UNCONDITIONALLY
   UNSTABLE for EVERY eps > 0 (so at most 8 stable states exist for any eps > 0, refuting 14),
   while for EVERY 0 < eps <= 1/10 (the paper's range), the 2 synchronous nonzero states ALSO have
   strictly positive transverse trace tr = 23/50 - 2 eps > 0 (leaving at most 6 stable states).
-/

namespace BioProblems.CoupledFHNDiscriminantAudit

noncomputable section

/-- Reduced equilibrium residual f_i(x1, x2, x3) after eliminating y_i = x_i / b (a = 0, c = 1 - 1/b). -/
def eqRes (c g x s : ℝ) : ℝ :=
  c * x - x ^ 3 / 3 + g * (3 * x - s)

/-- Predicate that (x1, x2, x3) is an equilibrium x-vector of the 3-neuron FHN network (a = 0). -/
def IsEquilibrium3 (c g x1 x2 x3 : ℝ) : Prop :=
  let s := x1 + x2 + x3
  eqRes c g x1 s = 0 ∧ eqRes c g x2 s = 0 ∧ eqRes c g x3 s = 0

/-- Exact Case 3 cubic polynomial P(c, g, t) in t = u^2 for 2-equal equilibria (u, u, w). -/
def case3Cubic (c g t : ℝ) : ℝ :=
  t ^ 3 - (6 * c + 9 * g) * t ^ 2 + (9 * c ^ 2 + 27 * c * g + 27 * g ^ 2) * t
    - 27 * g ^ 2 * (c + 3 * g)

/-- Standard discriminant of a monic cubic t^3 + p t^2 + q t + r. -/
def cubicDisc (p q r : ℝ) : ℝ :=
  p ^ 2 * q ^ 2 - 4 * q ^ 3 - 4 * p ^ 3 * r - 27 * r ^ 2 + 18 * p * q * r

/-- Closed-form radical discriminant thresholds g_-(c) and g_+(c). -/
def gMinus (c : ℝ) : ℝ :=
  c * (Real.sqrt 3 - Real.sqrt (3 + 2 * Real.sqrt 3)) / 6

def gPlus (c : ℝ) : ℝ :=
  c * (Real.sqrt 3 + Real.sqrt (3 + 2 * Real.sqrt 3)) / 6

/-- Reduced 3x3 Jacobian matrix M(c, g, x1, x2, x3) = ∂f_i/∂x_j (Schur complement of 6x6 J). -/
def reducedJac3 (c g x1 x2 x3 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![c - x1 ^ 2 + 2 * g, -g, -g;
     -g, c - x2 ^ 2 + 2 * g, -g;
     -g, -g, c - x3 ^ 2 + 2 * g]

/-- Full 6x6 Jacobian matrix J_6D(b, eps, g, x1, x2, x3) of Eq. (1) in block order (x1,x2,x3,y1,y2,y3). -/
def fullJac6 (b eps g x1 x2 x3 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1 - x1 ^ 2 + 2 * g, -g, -g, -1, 0, 0;
     -g, 1 - x2 ^ 2 + 2 * g, -g, 0, -1, 0;
     -g, -g, 1 - x3 ^ 2 + 2 * g, 0, 0, -1;
     eps, 0, 0, -b * eps, 0, 0;
     0, eps, 0, 0, -b * eps, 0;
     0, 0, eps, 0, 0, -b * eps]

/-- 2x2 longitudinal Jacobian block at synchronous equilibrium (x, x, x). -/
def syncLongBlock (b eps x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - x ^ 2, -1;
     eps, -b * eps]

/-- 2x2 transverse Jacobian block at synchronous equilibrium (x, x, x) and antisymmetric
    block at 2-equal equilibrium (u, u, w). -/
def transBlock (b eps g u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - u ^ 2 + 3 * g, -1;
     eps, -b * eps]

/-- Exact symmetric 2x2 reduced-Jacobian determinant det(M_sym) at a Case 3 state (u, u, w)
    expressed as a polynomial in t = u^2 (after substituting w^2 = 3c + 9g - 2t - c t/g + t^2/(3g)). -/
def case3DetMsym (c g t : ℝ) : ℝ :=
  (-6 * c ^ 2 * g + 3 * c ^ 2 * t - 27 * c * g ^ 2 + 15 * c * g * t - 4 * c * t ^ 2
    - 27 * g ^ 3 + 27 * g ^ 2 * t - 7 * g * t ^ 2 + t ^ 3) / (3 * g)

/-- Quadratic remainder of 3 g det(M_sym) modulo P(c, g, t). -/
def case3DetMsymQuad (c g t : ℝ) : ℝ :=
  2 * ((c + g) * t ^ 2 - (3 * c ^ 2 + 6 * c * g) * t + 27 * g ^ 3 - 3 * c ^ 2 * g)

/-- Non-vacuity witness: at Fig. 2's b = 2 (c = 1/2), g = 8/25 = 0.32, (sqrt(3/2), sqrt(3/2), sqrt(3/2))
    is a synchronous equilibrium whose transverse trace is strictly positive for eps = 1/10. -/
theorem nonvacuous :
    let x := Real.sqrt (3 / 2)
    IsEquilibrium3 (1 / 2) (8 / 25) x x x ∧
    (transBlock 2 (1 / 10) (8 / 25) x) 0 0 + (transBlock 2 (1 / 10) (8 / 25) x) 1 1 = 13 / 50 := by
  dsimp only
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [eqRes]
      have h3 : Real.sqrt (3 / 2) ^ 3 = Real.sqrt (3 / 2) ^ 2 * Real.sqrt (3 / 2) := by ring
      rw [h3, hsq]
      ring
  · simp only [transBlock, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    rw [hsq]
    norm_num

end

end BioProblems.CoupledFHNDiscriminantAudit
