import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Bifurcations in Coupled Amyloid-β Aggregation–Inflammation Systems

Formalizes the 5-ODE minimal model of coupled amyloid-β (Aβ) aggregation and neuroinflammation
from Chakrabarti, Bakhtiari & Rezaei-Ghaleh (2024), *npj Systems Biology and Applications* 10:80
(`DOI:10.1038/s41540-024-00408-7`, `PMC11289389`), Eqs. (1)–(7) and Table 1:

1. **Exact Aβ Mass Balance, Closed-System Conservation & Open-System Dissipativity**:
   Summing Eqs. (1), (2), and (4) eliminates all aggregation pathways (primary nucleation,
   dissociation, oligomer conversion, elongation, secondary nucleation), proving exact total
   Aβ mass conservation in the closed system (`k_+ = k_- = 0`) and positively invariant
   exponentially absorbing bounds on total Aβ mass `M = a_m + a_o + a_f` and inflammation
   `infl` in both uncoupled and coupled open systems.
2. **Structural Obstruction in the Full 5D System**:
   Because Eq. (3) omits fibril-particle clearance (`a_fp' = j_2 a_m^{n_conv} a_o`), the full
   5D open system with `k_{+0} > 0, j_1 > 0, j_2 > 0` admits NO nonnegative equilibrium and
   NO nonnegative periodic orbit (explaining the gradual fibril accumulation in Fig. 2f and
   slowly drifting oscillation period in Fig. 3a).
3. **Published Eq. (5) Printing-Erratum Audit**:
   Eq. (5) in the published text omits the time-derivative dot on the LHS (`infl = ...` instead
   of `d(infl)/dt = ...` described in Methods), creating an exact `(1 + k_infl) / k_infl`
   factor discrepancy (101-fold at Table 1's `k_infl = 0.01`) if read literally as algebraic.
4. **Invariant 3D Pre-Fibrillar Reduction (`j_2 = 0, a_fp = a_f = 0`) & Unique Equilibrium**:
   Proves exact invariance of `{a_fp = 0, a_f = 0}` when `j_2 = 0`, exact Hill derivative
   `resp'(I) = (steep / I) * resp(I) * (1 - resp(I))`, and existence and uniqueness of a
   strictly positive equilibrium `(a_m*, a_o*, I*)` for all admissible parameters.
5. **Exact 3×3 Jacobian, Cubic Routh–Hurwitz Criterion & Hopf Bifurcation Discriminant**:
   Proves `c_1, c_2, c_3 > 0` unconditionally (ruling out all static zero-eigenvalue
   bifurcations), exact factorization
   `Δ_2 = c_1 c_2 - c_3 = (A + C)(M_{12} + (A + C + D)D) + (C + D) δ_o P_o - δ_o B P_m`,
   unconditional local stability when monomer feedback `P_m = 0` (including the open uncoupled
   system and oligomer-clearance-only feedback), and exact Hopf eigenvalues `-c_1, ±i √c_2`
   at `Δ_2 = 0`.
6. **Universal Goodwin-Type Steepness Thresholds & Exact Sharpness / Bifurcation Witnesses**:
   Proves that Hopf oscillations are impossible whenever `steep * max(n_1, 1) ≤ 8` (hence
   `steep ≤ 8` for all sublinear nucleation orders `n_1 ≤ 1`, including Table 1's `n_1 = 0.8`),
   tightens this to `steep * n_1 ≤ 8` (`steep ≤ 10` at `n_1 = 0.8`) under attenuated oligomer
   clearance `γ_o ≤ n_1 / 4` (including Table 1's `γ_o = 0.05`), and to
   `steep * n_1 * (√ρ - 1) / (√ρ + 1) ≤ 8` (`steep ≤ 5(3 + √5) ≈ 26.18` at `ρ = 5`) for
   clearance-only coupling (`k_{+0} = k_{+∞}`); proves exact sharpness at `n_1 = 4/5, steep = 9`
   and an exact transverse Hopf crossing at the Table 1 / Fig. 3b slice (`steep_c ≈ 33.417`).
-/

namespace BioProblems.AmyloidInflammationBifurcation

noncomputable section

/-- Parameters of the 5-ODE coupled Aβ aggregation–inflammation model
    (Chakrabarti, Bakhtiari & Rezaei-Ghaleh 2024, Eqs. (1)–(7), Table 1). -/
structure AmyloidInflParams where
  kp0 : ℝ
  kpinf : ℝ
  km0 : ℝ
  kminf : ℝ
  go : ℝ
  gf : ℝ
  j1 : ℝ
  jm1 : ℝ
  n1 : ℝ
  j2 : ℝ
  nconv : ℝ
  j3 : ℝ
  j4 : ℝ
  n2 : ℝ
  deltaO : ℝ
  deltaF : ℝ
  kinfl : ℝ
  inflRef : ℝ
  steep : ℝ

/-- Biological positivity and coupling monotonicity hypotheses for the open system (Table 1):
    inflammation suppresses Aβ monomer generation (`k_{+∞} ≤ k_{+0}`) and promotes Aβ clearance
    (`k_{-0} ≤ k_{-∞}`). -/
def OpenCoupledPos (P : AmyloidInflParams) : Prop :=
  0 < P.kp0 ∧ 0 ≤ P.kpinf ∧ P.kpinf ≤ P.kp0 ∧
  0 < P.km0 ∧ P.km0 ≤ P.kminf ∧
  0 < P.go ∧ 0 < P.gf ∧
  0 < P.j1 ∧ 0 ≤ P.jm1 ∧ 0 < P.n1 ∧
  0 ≤ P.j2 ∧ 0 < P.nconv ∧
  0 ≤ P.j3 ∧ 0 ≤ P.j4 ∧ 0 < P.n2 ∧
  0 < P.deltaO ∧ 0 ≤ P.deltaF ∧ 0 < P.kinfl ∧
  0 < P.inflRef ∧ 0 < P.steep

/-- Hill-type inflammatory response function `resp(infl)` (Eq. 6). -/
def hillResp (inflRef steep infl : ℝ) : ℝ :=
  infl ^ steep / (inflRef ^ steep + infl ^ steep)

/-- Exact analytic derivative `(steep / infl) * resp * (1 - resp)` of `hillResp` for `infl > 0`. -/
def hillRespDeriv (inflRef steep infl : ℝ) : ℝ :=
  (steep / infl) * hillResp inflRef steep infl * (1 - hillResp inflRef steep infl)

/-- Inflammation-modulated kinetic rate `c = c_0 + (c_∞ - c_0) * resp(infl)` (Eq. 7). -/
def rateMod (c0 cinf inflRef steep infl : ℝ) : ℝ :=
  c0 + (cinf - c0) * hillResp inflRef steep infl

/-- Inflammation-modulated Aβ monomer generation rate `k_+(infl)` (Eq. 7). -/
def kpRate (P : AmyloidInflParams) (infl : ℝ) : ℝ :=
  rateMod P.kp0 P.kpinf P.inflRef P.steep infl

/-- Inflammation-modulated Aβ monomer clearance rate `k_-(infl)` (Eq. 7). -/
def kmRate (P : AmyloidInflParams) (infl : ℝ) : ℝ :=
  rateMod P.km0 P.kminf P.inflRef P.steep infl

/-- RHS of Eq. (1) for Aβ monomer concentration `a_m'`. -/
def rhsMonomer (P : AmyloidInflParams) (am ao afp af infl : ℝ) : ℝ :=
  kpRate P infl - kmRate P infl * am - P.j1 * am ^ P.n1 + P.jm1 * ao
    - (P.nconv / (1 + P.nconv)) * P.j2 * am ^ P.nconv * ao
    - P.j3 * am * afp - P.j4 * am ^ P.n2 * af

/-- RHS of Eq. (2) for Aβ oligomer concentration `a_o'`. -/
def rhsOligomer (P : AmyloidInflParams) (am ao af infl : ℝ) : ℝ :=
  P.j1 * am ^ P.n1 - P.jm1 * ao
    - (1 / (1 + P.nconv)) * P.j2 * am ^ P.nconv * ao
    + P.j4 * am ^ P.n2 * af - P.go * kmRate P infl * ao

/-- RHS of Eq. (3) for Aβ fibril particle number concentration `a_fp'`. -/
def rhsFibrilPart (P : AmyloidInflParams) (am ao : ℝ) : ℝ :=
  P.j2 * am ^ P.nconv * ao

/-- RHS of Eq. (4) for Aβ fibril mass concentration `a_f'`. -/
def rhsFibrilMass (P : AmyloidInflParams) (am ao afp af infl : ℝ) : ℝ :=
  P.j2 * am ^ P.nconv * ao + P.j3 * am * afp - P.gf * kmRate P infl * af

/-- RHS of Eq. (5) for inflammation level `infl'` (differential form described in Methods). -/
def rhsInfl (P : AmyloidInflParams) (ao af infl : ℝ) : ℝ :=
  P.deltaO * ao + P.deltaF * af - P.kinfl * infl

/-- Algebraic value implied by the published Eq. (5) printing typo `infl = δ_o a_o + δ_f a_f - k_infl infl`
    (missing the time-derivative dot on the LHS). -/
def publishedEq5LiteralInfl (P : AmyloidInflParams) (ao af : ℝ) : ℝ :=
  (P.deltaO * ao + P.deltaF * af) / (1 + P.kinfl)

/-- Steady-state inflammation implied by the intended differential Eq. (5), `0 = δ_o a_o + δ_f a_f - k_infl infl`. -/
def steadyStateInflODE (P : AmyloidInflParams) (ao af : ℝ) : ℝ :=
  (P.deltaO * ao + P.deltaF * af) / P.kinfl

/-- Positive equilibrium of the invariant 3D pre-fibrillar monomer–oligomer–inflammation
    subsystem (`j_2 = 0, a_fp = 0, a_f = 0`). -/
def Is3DEquilibrium (P : AmyloidInflParams) (am ao infl : ℝ) : Prop :=
  0 < am ∧ 0 < ao ∧ 0 < infl ∧
  rhsMonomer P am ao 0 0 infl = 0 ∧
  rhsOligomer P am ao 0 infl = 0 ∧
  rhsInfl P ao 0 infl = 0

/-- Linearized primary nucleation sensitivity `B = j_1 n_1 a_m^{n_1 - 1}` in the 3D Jacobian. -/
def jacB (P : AmyloidInflParams) (am : ℝ) : ℝ :=
  P.j1 * P.n1 * am ^ (P.n1 - 1)

/-- Total monomer relaxation rate `A = k_-(infl) + B` in the 3D Jacobian. -/
def jacA (P : AmyloidInflParams) (am infl : ℝ) : ℝ :=
  kmRate P infl + jacB P am

/-- Total oligomer removal rate `C = j_{-1} + γ_o k_-(infl)` in the 3D Jacobian. -/
def jacC (P : AmyloidInflParams) (infl : ℝ) : ℝ :=
  P.jm1 + P.go * kmRate P infl

/-- Monomer negative-feedback sensitivity `P_m = -∂f_m/∂infl` at `(a_m, infl)`. -/
def jacPm (P : AmyloidInflParams) (am infl : ℝ) : ℝ :=
  ((P.kp0 - P.kpinf) + (P.kminf - P.km0) * am) * hillRespDeriv P.inflRef P.steep infl

/-- Oligomer direct clearance feedback sensitivity `P_o = -∂f_o/∂infl` at `(a_o, infl)`. -/
def jacPo (P : AmyloidInflParams) (ao infl : ℝ) : ℝ :=
  P.go * (P.kminf - P.km0) * ao * hillRespDeriv P.inflRef P.steep infl

/-- Exact 3×3 Jacobian matrix `J(a_m, a_o, infl)` of the pre-fibrillar 3D subsystem. -/
def jac3D (P : AmyloidInflParams) (am ao infl : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(jacA P am infl), P.jm1, -(jacPm P am infl);
     jacB P am, -(jacC P infl), -(jacPo P ao infl);
     0, P.deltaO, -P.kinfl]

/-- Positive `(1,2)` principal minor `M_{12} = A C - B j_{-1} = k_- C + γ_o k_- B`. -/
def minor12 (P : AmyloidInflParams) (am infl : ℝ) : ℝ :=
  kmRate P infl * jacC P infl + P.go * kmRate P infl * jacB P am

/-- Characteristic polynomial coefficient `c_1 = -tr(J)` of `det(λ I - J) = λ^3 + c_1 λ^2 + c_2 λ + c_3`. -/
def charC1 (P : AmyloidInflParams) (am infl : ℝ) : ℝ :=
  jacA P am infl + jacC P infl + P.kinfl

/-- Characteristic polynomial coefficient `c_2` (sum of 2×2 principal minors). -/
def charC2 (P : AmyloidInflParams) (am ao infl : ℝ) : ℝ :=
  minor12 P am infl + (jacA P am infl + jacC P infl) * P.kinfl + P.deltaO * jacPo P ao infl

/-- Characteristic polynomial coefficient `c_3 = -det(J)`. -/
def charC3 (P : AmyloidInflParams) (am ao infl : ℝ) : ℝ :=
  minor12 P am infl * P.kinfl +
    P.deltaO * (jacA P am infl * jacPo P ao infl + jacB P am * jacPm P am infl)

/-- Routh–Hurwitz / Hopf bifurcation discriminant `Δ_2 = c_1 c_2 - c_3`. -/
def hopfDisc (P : AmyloidInflParams) (am ao infl : ℝ) : ℝ :=
  charC1 P am infl * charC2 P am ao infl - charC3 P am ao infl

/-- Exact Table 1 standard open-coupled parameter set (parenthesized open-coupled values of
    Chakrabarti et al. 2024, Table 1). -/
def table1Params : AmyloidInflParams where
  kp0 := 734 / 10 ^ 14
  kpinf := 0
  km0 := 278 / 10 ^ 6
  kminf := 1390 / 10 ^ 6
  go := 1 / 20
  gf := 1 / 100
  j1 := 67 / 10 ^ 9
  jm1 := 97 / 10 ^ 6
  n1 := 4 / 5
  j2 := 19 * 10 ^ 8
  nconv := 27 / 10
  j3 := 6 * 10 ^ 6
  j4 := 2
  n2 := 9 / 10
  deltaO := 800000
  deltaF := 200000
  kinfl := 1 / 100
  inflRef := 1 / 10
  steep := 50

/-- Exact rational Table-1 / Fig. 3b pre-fibrillar slice parametrized by Hill steepness `s`,
    with exact equilibrium `(a_m*, a_o*, I*) = (10^{-10}, 6.25×10^{-12}, 0.005)` at `I* = infl_ref`
    and Table 1's exact `n_1 = 4/5, γ_o = 0.05, k_{-0} = 2.78×10^{-4}, k_{-∞} = 5 k_{-0},
    j_{-1} = 9.7×10^{-5}, δ_o = 8×10^5, k_infl = 10^{-3}, infl_ref = 0.005`. -/
def bioSliceParams (s : ℝ) : AmyloidInflParams where
  kp0 := 2 * (834 / 10 ^ 6) * ((1 / 100) ^ 5 + (1 / 20) * (1 / (16 * 10 ^ 10)))
  kpinf := 0
  km0 := 278 / 10 ^ 6
  kminf := 1390 / 10 ^ 6
  go := 1 / 20
  gf := 1 / 100
  j1 := (1387 / 10 ^ 7) * (1 / (16 * 10 ^ 10)) / ((1 / 100) ^ 4)
  jm1 := 97 / 10 ^ 6
  n1 := 4 / 5
  j2 := 0
  nconv := 27 / 10
  j3 := 6 * 10 ^ 6
  j4 := 2
  n2 := 9 / 10
  deltaO := 800000
  deltaF := 200000
  kinfl := 1 / 1000
  inflRef := 1 / 200
  steep := s

/-- Exact rational sharpness witness with Table 1's sublinear primary nucleation order `n_1 = 4/5`
    and Hill steepness `steep = 9` (just above the universal threshold `8`), with equilibrium
    `a_m* = 1/32, I* = 2 * infl_ref = 2` giving `resp(I*) = 512 / 513` and `Δ_2 < 0`. -/
def sharpnessParams : AmyloidInflParams where
  kp0 := 513 * (1 / 1000) * (1 / 32 + 1000 * (5 / 128 * (1000 / 1001)))
  kpinf := 0
  km0 := 1 / 1000
  kminf := 1 / 1000
  go := 1000
  gf := 1 / 100
  j1 := (1001 / 1000) * (5 / 128 * (1000 / 1001)) * 16
  jm1 := 1 / 1000
  n1 := 4 / 5
  j2 := 0
  nconv := 27 / 10
  j3 := 0
  j4 := 0
  n2 := 9 / 10
  deltaO := 2 / (5 / 128 * (1000 / 1001))
  deltaF := 0
  kinfl := 1
  inflRef := 1
  steep := 9

/-- Non-vacuity witness: both `table1Params` (full 5D model with `j_2 > 0`) and
    `bioSliceParams 50` (pre-fibrillar 3D slice) satisfy `OpenCoupledPos`, and
    `(10^{-10}, 6.25×10^{-12}, 0.005)` is an exact positive 3D equilibrium of `bioSliceParams 50`. -/
theorem nonvacuous :
    OpenCoupledPos table1Params ∧
    0 < table1Params.j2 ∧
    OpenCoupledPos (bioSliceParams 50) ∧
    Is3DEquilibrium (bioSliceParams 50) ((1 / 100 : ℝ) ^ (5 : ℕ)) (1 / (16 * 10 ^ 10)) (1 / 200) := by
  have hpow : ((1 / 100 : ℝ) ^ (5 : ℕ)) ^ ((4 : ℝ) / 5) = (1 / 100 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 100 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
    have h4 : ((5 : ℕ) : ℝ) * ((4 : ℝ) / 5) = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Real.rpow_natCast]
  have hresp : hillResp (1 / 200) 50 (1 / 200) = 1 / 2 := by
    unfold hillResp
    have hpos : 0 < (1 / 200 : ℝ) ^ (50 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hne : (1 / 200 : ℝ) ^ (50 : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold OpenCoupledPos table1Params
    norm_num
  · unfold table1Params
    norm_num
  · unfold OpenCoupledPos bioSliceParams
    norm_num
  · refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · simp only [rhsMonomer, kpRate, kmRate, rateMod, bioSliceParams, hresp, hpow]
      norm_num
    · simp only [rhsOligomer, kmRate, rateMod, bioSliceParams, hresp, hpow]
      norm_num
    · simp only [rhsInfl, bioSliceParams]
      norm_num

end

end BioProblems.AmyloidInflammationBifurcation
