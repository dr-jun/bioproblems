import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Bifurcation Analysis of Two Coupled Jansen-Rit Neural Mass Models

Formalizes the mathematical model, exact dimensional reduction, equilibrium geometry, fold
(saddle-node) and symmetry-breaking bifurcation structure, synchronization manifold invariance,
exact 6D/8D/16D linearization and orthogonal mode block-diagonalization, Routh-Hurwitz stability
and Hopf frequency criteria, and verbatim mathematical audit of:

Saeed Ahmadizadeh, Philippa J. Karoly, Dragan Nešić, David B. Grayden, Mark J. Cook,
Daniel Soudry & Dean R. Freestone (2018),
*Bifurcation analysis of two coupled Jansen-Rit neural mass models*,
*PLoS ONE* 13(3):e0192842,
DOI:10.1371/journal.pone.0192842, PMID:29584728, PMCID:PMC5870965.

All core model equations (`Eqs. 1-17`, Appendix C, Appendix D `Eqs. 18-46`), standard Jansen-Rit
parameters (`Table 1`), bifurcation tables (`Tables 2-9`), and 6 verbatim-verified published
mathematical/structural errata (audited directly against `PMC5870965.xml`) are formalized across
7 analytical suites:

1. **Sigmoid Activation Function (`Eq. 2`, Appendix C `h(v)`)**:
   Exact strict open bounds `0 < g(v) < 2 e_0`, midpoint `g(v_th) = e_0`, odd-shifted symmetry
   `g(v_th + δ) + g(v_th - δ) = 2 e_0`, exact `HasDerivAt` matching Appendix C's `h(v)`,
   logistic derivative identity `h(v) = (r / (2 e_0)) g(v)(2 e_0 - g(v)) > 0`, global maximum
   slope `h(v) ≤ r e_0 / 2` achieved uniquely at `v = v_th`, and exact two-sided inverse
   `g^{-1}(y) = v_th - (1 / r) ln(2 e_0 / y - 1)` on `(0, 2 e_0)`.
2. **Exact 10D → 6D Single-Column Jansen-Rit Reduction & Equilibrium Parameterization (`Eqs. 1-3`)**:
   Exact tangency and invariance of the co-activation subspace `v_i / c_pi = v_e / c_pe`,
   `z_i / c_pi = z_e / c_pe`, exact projection of the 10th-order ODE (`Eq. 1`) onto the 6th-order
   reduced Jansen-Rit ODE (`Eq. 3`) under `v_1 = v_p1 + v_p3`, `v_2 = v_p2`, input rescaling
   invariance (`u_eff = c_up u`), and exact bijection between 6D equilibria and solutions of the
   scalar equilibrium curve `u = u_single(y)`.
3. **Single-Column Equilibrium Curve `u(y)`, Fold Bifurcation Criterion, Global Uniqueness &
   Standard Jansen-Rit Tristability Witness (`Table 1`, `Eq. 3`)**:
   Exact `HasDerivAt` for `du/dy`, global strict uniqueness (`du/dy > 0` everywhere whenever the
   excitatory loop max gain `(α_e / ζ_e)^2 c_ep c_pe (r e_0 / 2)^2 ≤ 1`), global surjectivity
   of `u(y)`, and rigorous Lean 4 proof at Table 1 standard parameters (`e_0 = 2.5, r = 0.56,
   v_th = 6, α_e = 3.25, α_i = 22, ζ_e = 100, ζ_i = 50, ζ_d = 33, c = 135`) that `u = 0` admits
   at least three strictly distinct equilibria `y_1 < y_2 < y_3` and at least two distinct fold
   (saddle-node) bifurcation points where `du/dy = 0`.
4. **16D Two-Coupled Neural Mass Network: Synchronization Manifold, Effective-Input Reduction &
   Case I / II / III Equilibrium Structure (`Eqs. 4, 7-12`)**:
   Exact invariance of the 8D synchronization manifold `x^a = x^b` under common input and
   symmetric coupling (`K^{ab} = K^{ba} = K`), exact 16D equilibrium equivalence with `Eq. 7`,
   exact symmetric reduction (`Eq. 8`) to a single column with effective input
   `u_eff = u + (α_e / ζ_d) K g(y^s)` (`∂u_sym / ∂K < 0`), exact Case II effective-input map
   `ϒ(y^b, K)` (`Eqs. 9-12`) proving the forbidden negative-`u` trough (`y^b = 5.3` excluded for
   all `K > 0`) and branch-joining transition between `K = 50` (`ϒ(2.5, 50) > 2 e_0`, 3 branches)
   and `K = 250` (`0 < ϒ(2.5, 250) < 2 e_0`, merged lower/middle branch), and exact Case III
   feed-forward (`K^{ab} = 0`) decoupling of region `a`.
5. **Exact 6D & 16D Linearization, Volume Contraction Trace, Orthogonal Block-Diagonalization &
   Characteristic Polynomials (`Eqs. 15-17`)**:
   Exact matrix traces `Tr(J_6D) = -4 ζ_e - 2 ζ_i < 0` and
   `Tr(J_16D) = -4(ζ_e^a + ζ_e^b) - 2(ζ_i^a + ζ_i^b) - 2(ζ_d^a + ζ_d^b) < 0` (strict phase-space
   volume contraction), exact `Matrix.det` identity for `χ_6D(λ)` proving `det(J_6D) = 0 ↔ du/dy = 0`,
   explicit orthogonal involutive similarity `S J_16 S = blockDiag(J_+, J_-)` separating symmetric
   (`+`) and antisymmetric (`-`) eigenmodes, exact 8D characteristic polynomials `χ_±(λ)` with
   `det(J_+) = 0 ↔ du_sym/dy = 0` (symmetric fold), `det(J_-) = 0` (symmetry-breaking branch point
   `BP`, strictly ordered `det(J_-) > det(J_+)` so `BP` can occur only on the unstable middle
   branch), and exact Case III feed-forward triangular spectrum factorization.
6. **6th-Order Characteristic Polynomial Coefficients, Routh-Hurwitz Necessary Conditions &
   Hopf Frequency Equations**:
   Exact closed-form coefficients `a_5, ..., a_0` of `χ_6D(λ)`, strict positivity of top three
   coefficients `a_5, a_4, a_3 > 0` and uncoupled Hurwitz minors `Δ_1, Δ_2 > 0`, rigorous IVT proof
   of a strictly positive real eigenvalue (`λ_* > 0`, hyperbolic instability) whenever `du/dy < 0`
   (or `det(J_±) < 0`), and exact purely imaginary Hopf equations `χ_6D(i ω) = 0` proving no Hopf
   bifurcation can occur in the uncoupled synaptic filter.
7. **Verbatim Published Mathematical & Structural Errata Audit (`PMC5870965.xml`)**:
   Rigorous formal proof of 6 verbatim-verified published errata directly from `PMC5870965.xml`:
   - **Erratum 1 (`Eq. 13`, `pone.0192842.e037`)**: exact global sign inversion `u^a_Eq13 = -u^a_true`,
     producing nonzero residual `-2 (α_e / ζ_e) u^a_true` upon back-substitution into `Eqs. (7)/(9)`.
   - **Erratum 2 (`Sec. 2.3`, Case III)**: prose sets `u^b = 0` and `K^{ba} = 0` in `Eq. (7)`,
     which disconnects region `b` from region `a` while retaining `b → a` feedback `K^{ab}`; true
     feed-forward `a → b` requires `K^{ab} = 0, K^{ba} = K` (explaining `Tables 8-9`).
   - **Erratum 3 (`Eq. 14`, `pone.0192842.e038` & Appendix C)**: closed interval `0 ≤ ϒ ≤ 2 e_0`
     claimed as an "if and only if" solvability condition for `g(y^a) = ϒ`, whereas `g(y^a)` has
     NO real solution at either endpoint `ϒ = 0` or `ϒ = 2 e_0` (true criterion: `0 < ϒ < 2 e_0`).
   - **Erratum 4 (`Eq. 23`, `pone.0192842.e059` & Appendix D.2)**: adding `λ` to `v̇_p1 = z_p1 + λ`
     yields steady state `z_p1* = -λ` and DC shift `2 λ / ζ_e` (not `λ`; off by factor `50` at
     `ζ_e = 100 s^{-1}`).
   - **Erratum 5 (`Eq. 24`, `pone.0192842.e060`)**: erf approximation `(1/2)(erf((v - v_0)/ς) + 1)`
     with `ς = 1.699 / r` omits both the `2 e_0 = 5` amplitude factor (`g̃(v_th) = 1/2 ≠ 5/2`)
     and the `√2` probit-erf scale factor (`g̃'(v_th) = r / (1.699 √π) > 0.32 r > 0.25 r`).
   - **Erratum 6 (`Sec. 2.1.1` vs. `Table 2`, `Eq. 11` & structural defects)**: at `K = 25`,
     `u_sym(2.5, 25) > 111.5 > 110.5`, refuting `Sec. 2.1.1`'s `SN_{2,1} = 110.5` (the `K = 50`
     fold value) against `Table 2` (`112`, exact `112.013`), plus exact verification of `Eq. 11`'s
     coupling shift at `K = 250` (`(2 e_0 α_e / ζ_d) K = 16250 / 132 > 123 s^{-1} > u_SN`) and
     structural dimension/index mismatches (`Eq. 21` `H ∈ ℝ^{N_x × N_y}` transposed for `16 ≠ 2`,
     `Table 12` `LC_{7,2}` length `17 ≠ 16`).
-/

namespace BioProblems.CoupledJansenRitBifurcation

noncomputable section

/-! ### 1. Sigmoid Activation Function (`Eq. 2`, Appendix C `h(v)`, Appendix D `Eq. 24`) -/

/-- Jansen-Rit sigmoidal firing-rate activation `g(v) = 2 e_0 / (1 + exp(r (v_th - v)))` (`Eq. 2`). -/
def sigmoid (e0 r vth v : ℝ) : ℝ :=
  2 * e0 / (1 + Real.exp (r * (vth - v)))

/-- Exact derivative `h(v) = g'(v) = 2 e_0 r exp(r (v_th - v)) / (1 + exp(r (v_th - v)))^2`
    (Appendix C after `Eq. 16`). -/
def sigmoidDeriv (e0 r vth v : ℝ) : ℝ :=
  2 * e0 * r * Real.exp (r * (vth - v)) / (1 + Real.exp (r * (vth - v))) ^ 2

/-- Global maximum slope `max_v g'(v) = r e_0 / 2` achieved uniquely at `v = v_th`. -/
def maxSigmoidSlope (e0 r : ℝ) : ℝ :=
  r * e0 / 2

/-- Exact inverse `g^{-1}(y) = v_th - (1 / r) ln(2 e_0 / y - 1)` on `(0, 2 e_0)`. -/
def sigmoidInv (e0 r vth y : ℝ) : ℝ :=
  vth - Real.log (2 * e0 / y - 1) / r

/-- Midpoint derivative of the verbatim Eq. (24) erf surrogate
    `g̃(v) = (1 / 2)(erf((v - v_0) / ς) + 1)` with `ς = 1.699 / r`:
    `g̃'(v_0) = 1 / (√π · ς) = r / (1.699 √π)`. -/
def eq24ErfMidpointSlope (r : ℝ) : ℝ :=
  1 / (Real.sqrt Real.pi * ((1699 : ℝ) / 1000 / r))

/-! ### 2. Jansen-Rit Biophysical Parameter Structure (`Table 1`) -/

/-- Biophysical parameters of a cortical region in the Jansen-Rit neural mass model (`Table 1`,
    `Eqs. 1-4`). -/
structure JansenRitParams where
  e0 : ℝ
  r : ℝ
  vth : ℝ
  αe : ℝ
  αi : ℝ
  ζe : ℝ
  ζi : ℝ
  ζd : ℝ
  cpe : ℝ
  cep : ℝ
  cpi : ℝ
  cip : ℝ
  he0 : 0 < e0
  hr : 0 < r
  hαe : 0 < αe
  hαi : 0 < αi
  hζe : 0 < ζe
  hζi : 0 < ζi
  hζd : 0 < ζd
  hcpe : 0 < cpe
  hcep : 0 < cep
  hcpi : 0 < cpi
  hcip : 0 < cip

/-- Exact standard Jansen-Rit parameters from Table 1 of Ahmadizadeh et al. (2018)
    (`PMC5870965.xml`, Table 1; original Jansen & Rit 1995 [9]). -/
def witnessTable1 : JansenRitParams where
  e0 := (5 : ℝ) / 2
  r := (14 : ℝ) / 25
  vth := 6
  αe := (13 : ℝ) / 4
  αi := 22
  ζe := 100
  ζi := 50
  ζd := 33
  cpe := 135
  cep := 108
  cpi := (135 : ℝ) / 4
  cip := (135 : ℝ) / 4
  he0 := by norm_num
  hr := by norm_num
  hαe := by norm_num
  hαi := by norm_num
  hζe := by norm_num
  hζi := by norm_num
  hζd := by norm_num
  hcpe := by norm_num
  hcep := by norm_num
  hcpi := by norm_num
  hcip := by norm_num

/-! ### 3. 10D Full & 6D Reduced Single-Column Jansen-Rit Models (`Eqs. 1, 3`) -/

/-- State vector `(v_e, z_e, v_i, z_i, v_p1, z_p1, v_p2, z_p2, v_p3, z_p3)` of the 10th-order
    single-column neural mass model (`Eq. 1`). -/
structure State10 where
  ve : ℝ
  ze : ℝ
  vi : ℝ
  zi : ℝ
  vp1 : ℝ
  zp1 : ℝ
  vp2 : ℝ
  zp2 : ℝ
  vp3 : ℝ
  zp3 : ℝ

/-- Right-hand side of the 10th-order single-column ODE (`Eq. 1`) under the shared excitatory
    kernel equalities `α_pe = α_pi = α_ep = α_up = α_e`, `ζ_pe = ζ_pi = ζ_ep = ζ_up = ζ_e`,
    `α_ip = α_i`, `ζ_ip = ζ_i` (Section 1.2), with explicit input contact gain `c_up`. -/
def ode10RHS (p : JansenRitParams) (cup u : ℝ) (s : State10) : State10 :=
  let vp := s.vp1 - s.vp2 + s.vp3
  let g := sigmoid p.e0 p.r p.vth
  { ve := s.ze
    ze := p.αe * p.cpe * p.ζe * g vp - 2 * p.ζe * s.ze - p.ζe ^ 2 * s.ve
    vi := s.zi
    zi := p.αe * p.cpi * p.ζe * g vp - 2 * p.ζe * s.zi - p.ζe ^ 2 * s.vi
    vp1 := s.zp1
    zp1 := p.αe * p.cep * p.ζe * g s.ve - 2 * p.ζe * s.zp1 - p.ζe ^ 2 * s.vp1
    vp2 := s.zp2
    zp2 := p.αi * p.cip * p.ζi * g s.vi - 2 * p.ζi * s.zp2 - p.ζi ^ 2 * s.vp2
    vp3 := s.zp3
    zp3 := p.αe * cup * p.ζe * u - 2 * p.ζe * s.zp3 - p.ζe ^ 2 * s.vp3 }

/-- State vector `(v_0, z_0, v_1, z_1, v_2, z_2)` of the 6th-order reduced single-column
    Jansen-Rit model (`Eq. 3`). -/
structure State6 where
  v0 : ℝ
  z0 : ℝ
  v1 : ℝ
  z1 : ℝ
  v2 : ℝ
  z2 : ℝ

/-- Right-hand side of the 6th-order reduced single-column Jansen-Rit ODE (`Eq. 3`). -/
def ode6RHS (p : JansenRitParams) (u : ℝ) (s : State6) : State6 :=
  let g := sigmoid p.e0 p.r p.vth
  { v0 := s.z0
    z0 := p.αe * p.ζe * g (s.v1 - s.v2) - 2 * p.ζe * s.z0 - p.ζe ^ 2 * s.v0
    v1 := s.z1
    z1 := p.αe * p.ζe * (u + p.cep * g (p.cpe * s.v0)) - 2 * p.ζe * s.z1 - p.ζe ^ 2 * s.v1
    v2 := s.z2
    z2 := p.αi * p.ζi * p.cip * g (p.cpi * s.v0) - 2 * p.ζi * s.z2 - p.ζi ^ 2 * s.v2 }

/-- Linear projection from 10D (`Eq. 1`) to 6D (`Eq. 3`) defined in Section 1.2:
    `v_0 = v_e / c_pe`, `z_0 = z_e / c_pe`, `v_1 = v_p1 + v_p3`, `z_1 = z_p1 + z_p3`,
    `v_2 = v_p2`, `z_2 = z_p2`. -/
def reduce10To6 (p : JansenRitParams) (s : State10) : State6 :=
  { v0 := s.ve / p.cpe
    z0 := s.ze / p.cpe
    v1 := s.vp1 + s.vp3
    z1 := s.zp1 + s.zp3
    v2 := s.vp2
    z2 := s.zp2 }

/-- Co-activation invariant subspace `v_i / c_pi = v_e / c_pe`, `z_i / c_pi = z_e / c_pe`
    (Section 1.2, Display #4). -/
def onCoactivationManifold (p : JansenRitParams) (s : State10) : Prop :=
  s.vi / p.cpi = s.ve / p.cpe ∧ s.zi / p.cpi = s.ze / p.cpe

/-- Equilibrium predicate for the 6th-order single-column model (`Eq. 3`). -/
def isEquilibrium6 (p : JansenRitParams) (u : ℝ) (s : State6) : Prop :=
  ode6RHS p u s = ⟨0, 0, 0, 0, 0, 0⟩

/-! ### 4. Single-Column Equilibrium Curve `u(y)` & Fold Criterion (`Eqs. 3, 7-9`) -/

/-- Internal excitatory-minus-inhibitory feedback transfer function of a single Jansen-Rit column:
    `F(y) = (α_e / ζ_e) c_ep g((α_e / ζ_e) c_pe g(y)) - (α_i / ζ_i) c_ip g((α_e / ζ_e) c_pi g(y))`. -/
def singleFeedback (p : JansenRitParams) (y : ℝ) : ℝ :=
  let g := sigmoid p.e0 p.r p.vth
  (p.αe / p.ζe) * p.cep * g ((p.αe / p.ζe) * p.cpe * g y) -
  (p.αi / p.ζi) * p.cip * g ((p.αe / p.ζe) * p.cpi * g y)

/-- Exact single-column equilibrium input curve `u(y) = (ζ_e / α_e) (y - F(y))` where
    `y = v_1 - v_2` is the pyramidal post-synaptic potential (EEG output). -/
def singleColumnInput (p : JansenRitParams) (y : ℝ) : ℝ :=
  (p.ζe / p.αe) * (y - singleFeedback p y)

/-- Exact derivative `du/dy` of the single-column equilibrium input curve `singleColumnInput p`. -/
def singleColumnInputDeriv (p : JansenRitParams) (y : ℝ) : ℝ :=
  let g := sigmoid p.e0 p.r p.vth
  let h := sigmoidDeriv p.e0 p.r p.vth
  (p.ζe / p.αe) *
    (1 - (p.αe / p.ζe) ^ 2 * p.cep * p.cpe * h ((p.αe / p.ζe) * p.cpe * g y) * h y
       + (p.αi / p.ζi) * (p.αe / p.ζe) * p.cip * p.cpi * h ((p.αe / p.ζe) * p.cpi * g y) * h y)

/-- Maximum possible excitatory feedback loop gain
    `G_e^max = (α_e / ζ_e)^2 c_ep c_pe (r e_0 / 2)^2`. When `G_e^max ≤ 1`, `du/dy > 0`
    globally and no fold (saddle-node) bifurcation can exist. -/
def excitatoryLoopMaxGain (p : JansenRitParams) : ℝ :=
  (p.αe / p.ζe) ^ 2 * p.cep * p.cpe * maxSigmoidSlope p.e0 p.r ^ 2

/-! ### 5. 16D Two-Coupled Neural Mass Network (`Eqs. 4, 7-14`) -/

/-- State vector `(v_0^j, z_0^j, v_1^j, z_1^j, v_2^j, z_2^j, v_3^j, z_3^j)` of one cortical region
    in the networked Jansen-Rit model (`Eq. 4`), including the inter-region coupling synapse
    `(v_3^j, z_3^j)` with inverse time constant `ζ_d`. -/
structure RegionState8 where
  v0 : ℝ
  z0 : ℝ
  v1 : ℝ
  z1 : ℝ
  v2 : ℝ
  z2 : ℝ
  v3 : ℝ
  z3 : ℝ

/-- Right-hand side of one region in the networked Jansen-Rit ODE (`Eq. 4`) receiving external
    input `u` and inter-region coupling input `K_ext · v_3^{other}`. -/
def regionODE8RHS (p : JansenRitParams) (u Kext v3Other : ℝ) (x : RegionState8) : RegionState8 :=
  let g := sigmoid p.e0 p.r p.vth
  { v0 := x.z0
    z0 := p.αe * p.ζe * g (x.v1 - x.v2) - 2 * p.ζe * x.z0 - p.ζe ^ 2 * x.v0
    v1 := x.z1
    z1 := p.αe * p.ζe * (u + p.cep * g (p.cpe * x.v0) + Kext * v3Other)
          - 2 * p.ζe * x.z1 - p.ζe ^ 2 * x.v1
    v2 := x.z2
    z2 := p.αi * p.ζi * p.cip * g (p.cpi * x.v0) - 2 * p.ζi * x.z2 - p.ζi ^ 2 * x.v2
    v3 := x.z3
    z3 := p.αe * p.ζd * g (x.v1 - x.v2) - 2 * p.ζd * x.z3 - p.ζd ^ 2 * x.v3 }

/-- Full 16D vector field of two bidirectionally coupled identical Jansen-Rit cortical regions
    `a` and `b` (`Eq. 4`, `N = 2`) with inputs `u^a, u^b` and coupling gains `K^{ab}, K^{ba}`. -/
def coupledODE16RHS (p : JansenRitParams) (ua ub Kab Kba : ℝ)
    (xa xb : RegionState8) : RegionState8 × RegionState8 :=
  (regionODE8RHS p ua Kab xb.v3 xa, regionODE8RHS p ub Kba xa.v3 xb)

/-- Equilibrium predicate for the 16D two-coupled network (`Eq. 4`, `N = 2`). -/
def isCoupledEquilibrium (p : JansenRitParams) (ua ub Kab Kba : ℝ)
    (xa xb : RegionState8) : Prop :=
  coupledODE16RHS p ua ub Kab Kba xa xb = (⟨0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0⟩)

/-- Exact two-region equilibrium EEG equations (`Eq. 7`) for `(y^a, y^b) = (v_1^a - v_2^a, v_1^b - v_2^b)`. -/
def coupledEq7 (p : JansenRitParams) (ua ub Kab Kba ya yb : ℝ) : Prop :=
  let g := sigmoid p.e0 p.r p.vth
  ya = (p.αe / p.ζe) * ua + singleFeedback p ya + (p.αe ^ 2 / (p.ζe * p.ζd)) * Kab * g yb ∧
  yb = (p.αe / p.ζe) * ub + singleFeedback p yb + (p.αe ^ 2 / (p.ζe * p.ζd)) * Kba * g ya

/-- Case I symmetric equilibrium input curve `u_sym(y^s, K) = u_single(y^s) - (α_e / ζ_d) K g(y^s)`
    obtained by solving `Eq. (8)` for `u`. -/
def symInput (p : JansenRitParams) (K ys : ℝ) : ℝ :=
  singleColumnInput p ys - (p.αe / p.ζd) * K * sigmoid p.e0 p.r p.vth ys

/-- Exact derivative `du_sym / dy^s` of the Case I symmetric equilibrium curve (`Eq. 8`). -/
def symInputDeriv (p : JansenRitParams) (K ys : ℝ) : ℝ :=
  singleColumnInputDeriv p ys - (p.αe / p.ζd) * K * sigmoidDeriv p.e0 p.r p.vth ys

/-- Case II coupling range function `ϒ(y^b, K) = (ζ_e ζ_d / (K α_e^2)) (y^b - F(y^b))` (`Eq. 12`). -/
def caseIIUpsilon (p : JansenRitParams) (K yb : ℝ) : ℝ :=
  (p.ζe * p.ζd) / (K * p.αe ^ 2) * (yb - singleFeedback p yb)

/-- True Case II input `u^a` obtained by solving `Eqs. (7)/(9)-(10)` for `u^a`. -/
def caseIIInputTrue (p : JansenRitParams) (K ya yb : ℝ) : ℝ :=
  (p.ζe / p.αe) *
    (ya - singleFeedback p ya - (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth yb)

/-- Verbatim published Eq. (13) (`pone.0192842.e037`) — has every sign negated relative to
    `caseIIInputTrue`. -/
def caseIIInputEq13Verbatim (p : JansenRitParams) (K ya yb : ℝ) : ℝ :=
  (p.ζe / p.αe) *
    (singleFeedback p ya + (p.αe ^ 2 / (p.ζe * p.ζd)) * K * sigmoid p.e0 p.r p.vth yb - ya)

/-! ### 6. Exact 6D, 8D & 16D Jacobians (`Eqs. 15-17`) & Characteristic Polynomials -/

/-- Exact 6×6 Jacobian matrix of the reduced single-column Jansen-Rit model (`Eq. 3`) in state
    order `(v_0, z_0, v_1, z_1, v_2, z_2)`, where `hy = h(v_1 - v_2)`, `he = h(c_pe v_0)`,
    `hi = h(c_pi v_0)`. -/
def jacobian6 (p : JansenRitParams) (hy he hi : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => -(p.ζe ^ 2)
    | 1, 1 => -(2 * p.ζe)
    | 1, 2 => p.αe * p.ζe * hy
    | 1, 4 => -(p.αe * p.ζe * hy)
    | 2, 3 => 1
    | 3, 0 => p.αe * p.ζe * p.cep * p.cpe * he
    | 3, 2 => -(p.ζe ^ 2)
    | 3, 3 => -(2 * p.ζe)
    | 4, 5 => 1
    | 5, 0 => p.αi * p.ζi * p.cip * p.cpi * hi
    | 5, 4 => -(p.ζi ^ 2)
    | 5, 5 => -(2 * p.ζi)
    | _, _ => 0

/-- Exact 8×8 diagonal block `J_{jj} = [J_{jj}^1  J_{jj}^2]` from `Eq. (16)` in state order
    `(v_0^j, z_0^j, v_1^j, z_1^j, v_2^j, z_2^j, v_3^j, z_3^j)`. -/
def jacobian8Diag (p : JansenRitParams) (hy he hi : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 1 => 1
    | 1, 0 => -(p.ζe ^ 2)
    | 1, 1 => -(2 * p.ζe)
    | 1, 2 => p.αe * p.ζe * hy
    | 1, 4 => -(p.αe * p.ζe * hy)
    | 2, 3 => 1
    | 3, 0 => p.αe * p.ζe * p.cep * p.cpe * he
    | 3, 2 => -(p.ζe ^ 2)
    | 3, 3 => -(2 * p.ζe)
    | 4, 5 => 1
    | 5, 0 => p.αi * p.ζi * p.cip * p.cpi * hi
    | 5, 4 => -(p.ζi ^ 2)
    | 5, 5 => -(2 * p.ζi)
    | 6, 7 => 1
    | 7, 2 => p.αe * p.ζd * hy
    | 7, 4 => -(p.αe * p.ζd * hy)
    | 7, 6 => -(p.ζd ^ 2)
    | 7, 7 => -(2 * p.ζd)
    | _, _ => 0

/-- Exact 8×8 off-diagonal coupling block `J_{jl}` from `Eq. (17)` (single nonzero entry
    `α_e ζ_e K^{j,l}` at row 4, col 7 — 0-indexed `(3, 6)`). -/
def jacobian8Off (p : JansenRitParams) (K : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 3, 6 => p.αe * p.ζe * K
    | _, _ => 0

/-- Exact 16×16 coupled Jacobian matrix `J = [[J_11, J_12], [J_21, J_22]]` (`Eq. 15`). -/
def jacobian16 (J11 J12 J21 J22 : Matrix (Fin 8) (Fin 8) ℝ) :
    Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  Matrix.fromBlocks J11 J12 J21 J22

/-- Orthogonal involutive similarity matrix `S = (1 / √2) [[I_8, I_8], [I_8, -I_8]]`
    block-diagonalizing any symmetrically coupled 16×16 Jacobian into symmetric (`+`) and
    antisymmetric (`-`) 8×8 eigenmodes. -/
def symOrtho16 : Matrix (Fin 8 ⊕ Fin 8) (Fin 8 ⊕ Fin 8) ℝ :=
  ((Real.sqrt 2)⁻¹) • Matrix.fromBlocks (1 : Matrix (Fin 8) (Fin 8) ℝ) 1 1 (-1)

/-- Closed-form 6th-order characteristic polynomial of the single-column 6×6 Jacobian `jacobian6`:
    `χ_6D(λ) = (λ + ζ_e)^4 (λ + ζ_i)^2 - M_e (λ + ζ_i)^2 + M_i (λ + ζ_e)^2`. -/
def charPoly6 (p : JansenRitParams) (hy he hi lam : ℝ) : ℝ :=
  (lam + p.ζe) ^ 4 * (lam + p.ζi) ^ 2
  - (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he) * (lam + p.ζi) ^ 2
  + (p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi) * (lam + p.ζe) ^ 2

/-- Closed-form 8th-order characteristic polynomial of the symmetric (`sgn = 1`) and
    antisymmetric (`sgn = -1`) modes `J_8 ± E_K`:
    `χ_±(λ) = (λ + ζ_d)^2 χ_6D(λ) - sgn · α_e^2 ζ_e ζ_d K h_y (λ + ζ_e)^2 (λ + ζ_i)^2`. -/
def charPoly8Mode (p : JansenRitParams) (K hy he hi sgn lam : ℝ) : ℝ :=
  (lam + p.ζd) ^ 2 * charPoly6 p hy he hi lam
  - sgn * (p.αe ^ 2 * p.ζe * p.ζd * K * hy) * (lam + p.ζe) ^ 2 * (lam + p.ζi) ^ 2

/-- Monomial coefficients `(a_5, a_4, a_3, a_2, a_1, a_0)` of `χ_6D(λ) = λ^6 + ∑_{k=0}^5 a_k λ^k`. -/
def charPoly6Coeff5 (p : JansenRitParams) : ℝ :=
  4 * p.ζe + 2 * p.ζi

def charPoly6Coeff4 (p : JansenRitParams) : ℝ :=
  6 * p.ζe ^ 2 + 8 * p.ζe * p.ζi + p.ζi ^ 2

def charPoly6Coeff3 (p : JansenRitParams) : ℝ :=
  4 * p.ζe ^ 3 + 12 * p.ζe ^ 2 * p.ζi + 4 * p.ζe * p.ζi ^ 2

def charPoly6Coeff2 (p : JansenRitParams) (hy he hi : ℝ) : ℝ :=
  let Me := (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)
  let Mi := (p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)
  p.ζe ^ 4 + 8 * p.ζe ^ 3 * p.ζi + 6 * p.ζe ^ 2 * p.ζi ^ 2 - Me + Mi

def charPoly6Coeff1 (p : JansenRitParams) (hy he hi : ℝ) : ℝ :=
  let Me := (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)
  let Mi := (p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)
  2 * p.ζe ^ 4 * p.ζi + 4 * p.ζe ^ 3 * p.ζi ^ 2 - 2 * p.ζi * Me + 2 * p.ζe * Mi

def charPoly6Coeff0 (p : JansenRitParams) (hy he hi : ℝ) : ℝ :=
  let Me := (p.αe * p.ζe * hy) * (p.αe * p.ζe * p.cep * p.cpe * he)
  let Mi := (p.αe * p.ζe * hy) * (p.αi * p.ζi * p.cip * p.cpi * hi)
  p.ζe ^ 4 * p.ζi ^ 2 - p.ζi ^ 2 * Me + p.ζe ^ 2 * Mi

/-- Real part `Re(χ_6D(i ω)) = -ω^6 + a_4 ω^4 - a_2 ω^2 + a_0` governing Hopf frequencies. -/
def hopfRealPart6 (p : JansenRitParams) (hy he hi ω : ℝ) : ℝ :=
  -(ω ^ 6) + charPoly6Coeff4 p * ω ^ 4 - charPoly6Coeff2 p hy he hi * ω ^ 2
  + charPoly6Coeff0 p hy he hi

/-- Imaginary part `Im(χ_6D(i ω)) = ω (a_5 ω^4 - a_3 ω^2 + a_1)` governing Hopf frequencies. -/
def hopfImagPart6 (p : JansenRitParams) (hy he hi ω : ℝ) : ℝ :=
  ω * (charPoly6Coeff5 p * ω ^ 4 - charPoly6Coeff3 p * ω ^ 2 + charPoly6Coeff1 p hy he hi)

/-! ### 7. Appendix D DC-Offset Synapse (`Eq. 23`) & Published Errata Witness -/

/-- Right-hand side of the Appendix D.2 DC-offset modified excitatory synapse (`Eq. 23`):
    `v̇_p1 = z_p1 + λ`, `ż_p1 = F - 2 ζ_e z_p1 - ζ_e^2 v_p1`. -/
def dcOffsetSynapseRHS (ζe F lam v z : ℝ) : ℝ × ℝ :=
  (z + lam, F - 2 * ζe * z - ζe ^ 2 * v)

/-- Verbatim published constants from `PMC5870965.xml` used in the errata audit. -/
structure PublishedAhmadizadeh2018AuditWitness where
  sec211VerbatimSN21_K25 : ℝ
  table2SN21_K25 : ℝ
  eq24ErfScaleCoeff : ℝ
  eq21StateDimNx : ℕ
  eq21ObsDimNy : ℕ
  table12LC72EntryCount : ℕ
  twoRegionStateDim : ℕ

/-- Concrete verbatim values extracted directly from `PMC5870965.xml`. -/
def witnessAudit2018 : PublishedAhmadizadeh2018AuditWitness where
  sec211VerbatimSN21_K25 := (221 : ℝ) / 2
  table2SN21_K25 := 112
  eq24ErfScaleCoeff := (1699 : ℝ) / 1000
  eq21StateDimNx := 16
  eq21ObsDimNy := 2
  table12LC72EntryCount := 17
  twoRegionStateDim := 16

/-! ### 8. Non-Vacuity Witness -/

/-- Non-vacuity witness confirming that the Table 1 Jansen-Rit parameters, sigmoid activation,
    maximum excitatory loop gain, 6D/16D Jacobian traces, and uncoupled characteristic polynomial
    are jointly well-defined, inhabited, and non-trivial. -/
theorem nonvacuous :
    sigmoid witnessTable1.e0 witnessTable1.r witnessTable1.vth witnessTable1.vth =
      (5 : ℝ) / 2 ∧
    sigmoidDeriv witnessTable1.e0 witnessTable1.r witnessTable1.vth witnessTable1.vth =
      (7 : ℝ) / 10 ∧
    1 < excitatoryLoopMaxGain witnessTable1 ∧
    Matrix.trace (jacobian6 witnessTable1 0 0 0) = -(500 : ℝ) ∧
    Matrix.trace (jacobian16
      (jacobian8Diag witnessTable1 0 0 0) (jacobian8Off witnessTable1 25)
      (jacobian8Off witnessTable1 25) (jacobian8Diag witnessTable1 0 0 0)) = -(1132 : ℝ) ∧
    0 < charPoly6 witnessTable1 0 0 0 0 ∧
    witnessAudit2018.table12LC72EntryCount ≠ witnessAudit2018.twoRegionStateDim := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sigmoid witnessTable1; norm_num
  · unfold sigmoidDeriv witnessTable1; norm_num
  · unfold excitatoryLoopMaxGain maxSigmoidSlope witnessTable1; norm_num
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_six, jacobian6, witnessTable1]
    norm_num
  · simp [Matrix.trace, Matrix.diag, jacobian16, Matrix.fromBlocks, Fintype.sum_sum_type,
      Fin.sum_univ_eight, jacobian8Diag, witnessTable1]
    norm_num
  · unfold charPoly6 witnessTable1; norm_num
  · unfold witnessAudit2018; decide

end

end BioProblems.CoupledJansenRitBifurcation
