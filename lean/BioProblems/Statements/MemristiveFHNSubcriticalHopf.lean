import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Subcritical Hopf Bifurcation, Asymmetric First Lyapunov Coefficients, and Transcritical Audit
# in a Flux-Controlled Memristive FitzHugh-Nagumo Neuron

Formalizes and audits the 3D electromagnetic-induction FitzHugh-Nagumo neuron model
of Fu, Kang & Xie (2018), *Frontiers in Computational Neuroscience* 12:6 (PMC5808182), Eq. (2):
  v'   = v (v - a) (1 - v) - w + k (alpha + 3 beta phi^2) v
  w'   = eps (v - d w)
  phi' = k1 v - k2 phi + phi_ext

Main results proved in `BioProblems.Proofs.MemristiveFHNSubcriticalHopf`:
1. Exact equilibrium factorization into resting branch E01 = (0, 0, phi_ext / k2) and
   quadratic branch A v^2 + B(phi_ext) v + C(phi_ext) = 0.
2. Exact 3x3 Jacobian characteristic polynomial factorization at E01, Hurwitz stability window,
   exact Hopf thresholds A, B (at paper parameters: phi_ext = ± (9/10) sqrt(7), exact rational
   Hopf frequency omega = 7/50), and non-zero transversality derivative.
3. Exact closed-form 3D Kuznetsov first Lyapunov coefficient l1(omega, mu, k1, k2, c2, m, q3)
   verified directly against the 3D complexified eigenbasis (A q = i omega q, A^T p = -i omega p,
   <p, q> = 1, A u0 = B(q, qbar), (2 i omega I - A) u2 = B(q, q)), yielding the first rigorous
   analytical proof that BOTH A and B are subcritical (l1(A) > 3.9 > 0, l1(B) > 7.7 > 0) AND
   strongly asymmetric (l1(B) - l1(A) > 3.7 > 0), explaining the asymmetric hysteresis in Fig. 2.
4. Published-paper bifurcation audit: proves that G and H (phi_ext = ± (3/10) sqrt(210) ≈ ± 4.3474)
   are TRANSCRITICAL bifurcations (where E01 persists for all phi_ext and exchanges a real eigenvalue
   with E02 as C(phi_ext) crosses zero transversely), refuting the paper's "saddle-knot" (saddle-node)
   label; and derives the true asymmetric saddle-node (fold) thresholds where E02 and E03 coalesce
   at phi_ext = -3/8 ± sqrt(17755)/40 (≈ -3.7062, +2.9562).
-/

namespace BioProblems.MemristiveFHNSubcriticalHopf

noncomputable section

/-- Parameters of the flux-controlled memristive FitzHugh-Nagumo neuron (Fu et al. 2018, Eq. 2). -/
structure MemristiveFHNParams where
  a : ℝ
  eps : ℝ
  d : ℝ
  k : ℝ
  alpha : ℝ
  beta : ℝ
  k1 : ℝ
  k2 : ℝ
  phi_ext : ℝ
  h_eps : 0 < eps
  h_d : 0 < d
  h_k : 0 < k
  h_beta : 0 < beta
  h_k1 : 0 < k1
  h_k2 : 0 < k2

/-- Paper parameter set (Fig. 1–4 of Fu et al. 2018):
    a = 0.5, eps = 0.02, d = 1, k = 1, alpha = 0.1, beta = 0.02, k1 = 0.5, k2 = 0.9. -/
noncomputable def paperParams (phi_ext : ℝ) : MemristiveFHNParams where
  a := 1 / 2
  eps := 1 / 50
  d := 1
  k := 1
  alpha := 1 / 10
  beta := 1 / 50
  k1 := 1 / 2
  k2 := 9 / 10
  phi_ext := phi_ext
  h_eps := by norm_num
  h_d := by norm_num
  h_k := by norm_num
  h_beta := by norm_num
  h_k1 := by norm_num
  h_k2 := by norm_num

/-- Vector field components of Eq. (2) in Fu et al. (2018). -/
def fv (p : MemristiveFHNParams) (v w phi : ℝ) : ℝ :=
  v * (v - p.a) * (1 - v) - w + p.k * (p.alpha + 3 * p.beta * phi ^ 2) * v

def fw (p : MemristiveFHNParams) (v w : ℝ) : ℝ :=
  p.eps * (v - p.d * w)

def fphi (p : MemristiveFHNParams) (v phi : ℝ) : ℝ :=
  p.k1 * v - p.k2 * phi + p.phi_ext

/-- Predicate that (v, w, phi) is an equilibrium of Eq. (2). -/
def IsEquilibrium (p : MemristiveFHNParams) (v w phi : ℝ) : Prop :=
  fv p v w phi = 0 ∧ fw p v w = 0 ∧ fphi p v phi = 0

/-- Quadratic coefficients A, B, C of the non-zero equilibrium branch A v^2 + B v + C = 0. -/
def coeffA (p : MemristiveFHNParams) : ℝ :=
  3 * p.k * p.k1 ^ 2 * p.beta / p.k2 ^ 2 - 1

def coeffB (p : MemristiveFHNParams) : ℝ :=
  6 * p.k * p.k1 * p.beta * p.phi_ext / p.k2 ^ 2 + 1 + p.a

def coeffC (p : MemristiveFHNParams) : ℝ :=
  3 * p.k * p.beta * p.phi_ext ^ 2 / p.k2 ^ 2 - p.a - 1 / p.d + p.k * p.alpha

/-- Diagonal excitability entry A1 = -a + k (alpha + 3 beta (phi_ext / k2)^2) at E01. -/
def A1Val (p : MemristiveFHNParams) : ℝ :=
  -p.a + p.k * (p.alpha + 3 * p.beta * (p.phi_ext / p.k2) ^ 2)

/-- 3x3 linearization Jacobian matrix J(v, w, phi) of Eq. (2). -/
def jacobian (p : MemristiveFHNParams) (v phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-3 * v ^ 2 + 2 * (1 + p.a) * v - p.a + p.k * (p.alpha + 3 * p.beta * phi ^ 2), -1, 6 * p.k * p.beta * phi * v;
     p.eps, -p.eps * p.d, 0;
     p.k1, 0, -p.k2]

/-- Characteristic matrix (lam * I - J(E01)) at E01 = (0, 0, phi_ext / k2). -/
def charMatrixE01 (p : MemristiveFHNParams) (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.scalar (Fin 3) lam - jacobian p 0 (p.phi_ext / p.k2)

/-- Discriminant Delta(phi_ext) = B^2 - 4 A C of the non-trivial equilibrium quadratic. -/
def quadDisc (p : MemristiveFHNParams) : ℝ :=
  coeffB p ^ 2 - 4 * coeffA p * coeffC p

/-- Exact closed-form 3D Kuznetsov first Lyapunov coefficient l1 at the Hopf bifurcation
    of E01 = (0, 0, phi0), expressed rationally in:
      omega = sqrt(eps * (1 - eps * d^2)) > 0,  mu = eps * d > 0,
      k1, k2 > 0,  c2 = 1 + a,  m = 6 * k * beta * phi0,  q3 = 3 * k * beta. -/
def firstLyapunovE01 (omega mu k1 k2 c2 m q3 : ℝ) : ℝ :=
  (2 * c2 ^ 2 * k2 ^ 7 * mu
    + 12 * c2 ^ 2 * k2 ^ 5 * mu * omega ^ 2
    + 18 * c2 ^ 2 * k2 ^ 3 * mu * omega ^ 4
    + 8 * c2 ^ 2 * k2 * mu * omega ^ 6
    + 4 * c2 * k1 * k2 ^ 6 * m * mu
    - c2 * k1 * k2 ^ 5 * m * mu ^ 2
    - 2 * c2 * k1 * k2 ^ 5 * m * omega ^ 2
    + 25 * c2 * k1 * k2 ^ 4 * m * mu * omega ^ 2
    - 7 * c2 * k1 * k2 ^ 3 * m * mu ^ 2 * omega ^ 2
    - 6 * c2 * k1 * k2 ^ 3 * m * omega ^ 4
    + 29 * c2 * k1 * k2 ^ 2 * m * mu * omega ^ 4
    - 6 * c2 * k1 * k2 * m * mu ^ 2 * omega ^ 4
    - 4 * c2 * k1 * k2 * m * omega ^ 6
    + 8 * c2 * k1 * m * mu * omega ^ 6
    + 2 * k1 ^ 2 * k2 ^ 5 * m ^ 2 * mu
    + 3 * k1 ^ 2 * k2 ^ 5 * omega ^ 2 * q3
    - k1 ^ 2 * k2 ^ 4 * m ^ 2 * mu ^ 2
    - 2 * k1 ^ 2 * k2 ^ 4 * m ^ 2 * omega ^ 2
    - 2 * k1 ^ 2 * k2 ^ 4 * mu * omega ^ 2 * q3
    + 14 * k1 ^ 2 * k2 ^ 3 * m ^ 2 * mu * omega ^ 2
    + 13 * k1 ^ 2 * k2 ^ 3 * omega ^ 4 * q3
    - 7 * k1 ^ 2 * k2 ^ 2 * m ^ 2 * mu ^ 2 * omega ^ 2
    - 2 * k1 ^ 2 * k2 ^ 2 * m ^ 2 * omega ^ 4
    - 8 * k1 ^ 2 * k2 ^ 2 * mu * omega ^ 4 * q3
    + 6 * k1 ^ 2 * k2 * m ^ 2 * mu * omega ^ 4
    + 4 * k1 ^ 2 * k2 * omega ^ 6 * q3
    - 3 * k2 ^ 7 * omega ^ 2
    - 18 * k2 ^ 5 * omega ^ 4
    - 27 * k2 ^ 3 * omega ^ 6
    - 12 * k2 * omega ^ 8) /
  (2 * k2 * omega ^ 3 * (k2 ^ 2 + omega ^ 2) ^ 2 * (k2 ^ 2 + 4 * omega ^ 2))

/-- 3D complexified Hopf linear operator A at E01 with A1 = mu and eps = omega^2 + mu^2. -/
def hopfLinC (omega mu k1 k2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(mu : ℂ), -1, 0;
     ((omega ^ 2 + mu ^ 2 : ℝ) : ℂ), -(mu : ℂ), 0;
     (k1 : ℂ), 0, -(k2 : ℂ)]

/-- Bilinear second-derivative tensor B(x, y) of shifted Eq. (2) at E01. -/
def bilinearB (c2 m : ℝ) (x y : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![2 * (c2 : ℂ) * x 0 * y 0 + (m : ℂ) * (x 0 * y 2 + x 2 * y 0), 0, 0]

/-- Trilinear third-derivative tensor C(x, y, z) of shifted Eq. (2) at E01. -/
def trilinearC (q3 : ℝ) (x y z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![-6 * x 0 * y 0 * z 0
      + 2 * (q3 : ℂ) * (x 0 * y 2 * z 2 + y 0 * x 2 * z 2 + z 0 * x 2 * y 2), 0, 0]

/-- Right eigenvector q of hopfLinC with eigenvalue +i*omega. -/
noncomputable def rightEigQ (omega mu k1 k2 : ℝ) : Fin 3 → ℂ :=
  ![1, (mu : ℂ) - Complex.I * (omega : ℂ), (k1 : ℂ) / ((k2 : ℂ) + Complex.I * (omega : ℂ))]

/-- Left eigenvector p of hopfLinC^T with eigenvalue -i*omega normalized by <p, q> = 1. -/
noncomputable def leftEigP (omega mu : ℝ) : Fin 3 → ℂ :=
  ![((omega : ℂ) + Complex.I * (mu : ℂ)) / (2 * (omega : ℂ)),
    -Complex.I / (2 * (omega : ℂ)),
    0]

/-- Hermitian inner product <p, v> = sum_j conj(p_j) * v_j on C^3. -/
def hermInner (u v : Fin 3 → ℂ) : ℂ :=
  star (u 0) * v 0 + star (u 1) * v 1 + star (u 2) * v 2

/-- Non-vacuity witness: paper parameters at Hopf threshold B (phi_ext = 9 sqrt(7) / 10)
    satisfy the Hopf criticality condition with positive exact rational frequency 7/50. -/
theorem nonvacuous :
    let phiB := (9 / 10 : ℝ) * Real.sqrt 7
    let p := paperParams phiB
    IsEquilibrium p 0 0 (phiB / p.k2) ∧
    A1Val p = p.eps * p.d ∧
    p.eps * (1 - p.eps * p.d ^ 2) = (7 / 50 : ℝ) ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩ <;> simp [fv, fw, fphi, paperParams]
  · simp only [A1Val, paperParams]
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h7]
    norm_num
  · simp only [paperParams]
    norm_num

end

end BioProblems.MemristiveFHNSubcriticalHopf
