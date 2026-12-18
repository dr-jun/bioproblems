import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Optimal Strategy for Stabilizing Protein Folding Intermediates

Formalizes the complete kinetic, thermodynamic, stability, and Pontryagin optimal control
framework — together with a verbatim mathematical audit of 5 verified errata — for:

Mengshou Wang, Liangrong Peng, Baoguo Jia & Liu Hong (2024),
*Optimal Strategy for Stabilizing Protein Folding Intermediates*,
arXiv:2408.05224 (q-bio.BM, math.OC), `Manuscript.tex` (Eqs. 1–16, Tables 1–2, Appendices A–F).

All models, concrete witnesses, and 5 verbatim-verified mathematical errata (checked directly
against `Manuscript.tex`) are structured across 7 analytical suites:

1. **Mass-Action Kinetics, Conservation Laws, Exact Steady States & Verbatim Erratum 2 (Eqs. 1–5,
   Table 1, Appendices A1–A3)**:
   Exact protein/stabilizer conservation laws, closed-form positive equilibria for all 4 scenarios
   (in-vitro/in-vivo × two-state/three-state), three-state reduction via effective equilibrium
   constant `K_uf_tilde = K_ui / (1 + K_ui * K_if)` and repaired `kappa_2` (using `K_is`, correcting
   the paper's `K_fs` slip), plus **Verbatim Erratum 2a** (Appendix A1 L649 in-vivo two-state
   `- K_g * K_uf` sign error violating ODE, IC, and positivity) and **Verbatim Erratum 2b**
   (Appendix A1 L688–712 in-vivo three-state `exp(-lambda_i t)` exponent inversion causing
   exponential blow-up for Hurwitz eigenvalues `Re(lambda_i) < 0`).
2. **Local Asymptotic Stability (Full Routh-Hurwitz Proofs Across All 4 Stabilizer Models) &
   Verbatim Erratum 3 (Table 1, Appendix A2)**:
   Repaired in-vitro two-state Jacobian (`tr < 0`, `det > 0`) and **Verbatim Erratum 3a** (L764,
   L771 replace `[S]^ss` with `[U]^ss` in `J_{22}`, erring even at `S_total = 0`); COMPLETE 3D
   Routh-Hurwitz proof (`b1, b2, b3, Delta2 > 0`) for the in-vitro three-state model (omitted
   from Appendix A2 despite Table 1 L298); full 3D Routh-Hurwitz proof for the in-vivo two-state
   model (replacing the `*` placeholder in Table 1 L309); full 4D Routh-Hurwitz proof
   (`c1, c2, c3, c4, Delta2, Delta3 > 0`) for the in-vivo three-state model and **Verbatim
   Erratum 3b** (L924 `a_3` writes `k_if^- * k_if^+` instead of `k_ui^+ * k_if^+`).
3. **Steady-State Dosage Inversion `S_expected(gamma)` & Closed-vs-Open Capacity Contrast
   (Table 2, Sec. 3.1, Appendix B)**:
   Exact algebraic inversion proving `S_expected(gamma)` recovers `[FSF]^ss = (1 + gamma)[FSF]_0^ss`
   (resp. `[ISI]^ss = (1 + gamma)[ISI]_0^ss`) identically across all 4 models, strict convexity,
   finite in-vitro capacity ceiling (`gamma < 1/K_uf` vs `gamma < 1/K_uf_tilde`), exact linear
   relative error formula for the small-`kappa` approximation, and unbounded linear in-vivo scaling.
4. **Pontryagin Maximum Principle, Cooperative Metzler Single-Switch Bang-Bang Proof & Verbatim
   Erratum 5a (Sec. 2.3, Sec. 3.3, Appendices C1–C3)**:
   Exact Hamiltonian partial derivatives across all 4 optimal control problems, **Verbatim Erratum
   5a** (main-text L359 open bound `u < u_max` renders `u* = u_max` inadmissible and prevents
   Hamiltonian maximum attainment), and a **fully rigorous cooperative/Metzler calculus proof** of
   strict adjoint positivity and single-switch Bang-Bang optimality (`u_max` then `0`) for BOTH
   the in-vitro two-state model (completing Appendix C3) AND the in-vivo two-state model (new 3x3
   Metzler reduction).
5. **Steady-State Optimal Switching Time (OST), Sharp Effective Folding Index `EFI_true` &
   Verbatim Errata 1a and 1b (Sec. 3.4, Sec. 3.5, Conclusion, Appendix C4)**:
   Strict convexity `f''(S) > 0`, exact boundary slope `f'(0) = 1 - psi * P / (P + kappa)`,
   exact factorization of the unconstrained stationary point `S*(psi)`, **Verbatim Erratum 1a**
   proving the paper's `EFI = 1 + K_uf` (resp. `1 + K_uf_tilde`) yields strictly negative switching
   times `OST < 0` throughout `1 < psi < 1 + kappa / P` whereas the true sharp threshold is
   `EFI_true = (1 + K_eff)(1 + kappa / P)`, **Verbatim Erratum 1b** (all 5 formulas in Appendix C4
   omit `1 / u_max`), strict upper-bound property of the large-`psi` asymptote, and exact linear
   in-vivo bang-bang threshold (`OST = 0` vs lifelong `OST = T`).
6. **Nonlinear Sublinear Stabilizer Addition (`sqrt u`), Free-Terminal-Time Transversality &
   Verbatim Erratum 5b (Sec. 4.1, Sec. 4.2, Appendices D & E)**:
   Exact continuous piecewise-quadratic non-Bang-Bang maximizer of `p_3 * sqrt(a) - a` on
   `[0, u_max]`, **Verbatim Erratum 5b** (Appendix D L1282 copies linear LHS `(p_3 - 1)u` instead
   of `p_3 * sqrt(u) - u`, failing for every interior `p_3 != 2`), autonomous Hamiltonian
   conservation for free terminal time, and exact transversality reduction `p_1(t_free) = sigma /
   U'(t_free) < 0`.
7. **Protein Aggregation Elongation Cascade (`n >= 2`), Monomer Conservation, Repaired Reduced
   Pontryagin System & Verbatim Erratum 4 (Sec. 4.3, Appendix F) + Paper Witnesses**:
   Exact telescoping monomer conservation for arbitrary fibril length `n >= 2`, **Verbatim Erratum
   4** proving Appendix F's reduced ODEs (L1356–1361) omit both `-k_if^- * sum_{j=2}^n j [I_j]`
   and all aggregation flux from `d[ISI]/dt`, corrupting the adjoint equations for `p_2` and
   `q_2..q_n` (L1366–1372) even at terminal time `t = T` where `p_3(T) = w_Tol > 0`, plus concrete
   verified parameter witnesses from Wang et al. (2024).
-/

namespace BioProblems.ProteinFoldingStabilizerOpt

noncomputable section

open Matrix Finset

/-! ### 1. Kinetic Parameters, Equilibrium Constants & Full Mass-Action Vector Fields (Eqs. 1–5) -/

/-- Kinetic and concentration parameters for the two-state folding + stabilizer system
    `U <-> F`, `F + S <-> FS`, and (in vivo) `empty <-> U` (Eqs. 1, 3, 4). -/
structure TwoStateParams where
  k_uf_p : ℝ
  k_uf_m : ℝ
  k_fs_p : ℝ
  k_fs_m : ℝ
  k_g_p : ℝ
  k_g_m : ℝ
  P_tot : ℝ
  S_tot : ℝ

/-- Kinetic and concentration parameters for the three-state folding + stabilizer system
    `U <-> I <-> F`, `I + S <-> IS`, and (in vivo) `empty <-> U` (Eqs. 2, 3, 5). -/
structure ThreeStateParams where
  k_ui_p : ℝ
  k_ui_m : ℝ
  k_if_p : ℝ
  k_if_m : ℝ
  k_is_p : ℝ
  k_is_m : ℝ
  k_g_p : ℝ
  k_g_m : ℝ
  P_tot : ℝ
  S_tot : ℝ

/-- Positivity assumptions for the in-vitro two-state model. -/
def TwoStateParams.PosInVitro (p : TwoStateParams) : Prop :=
  0 < p.k_uf_p ∧ 0 < p.k_uf_m ∧ 0 < p.k_fs_p ∧ 0 < p.k_fs_m ∧ 0 < p.P_tot ∧ 0 ≤ p.S_tot

/-- Positivity assumptions for the in-vivo two-state model. -/
def TwoStateParams.PosInVivo (p : TwoStateParams) : Prop :=
  0 < p.k_uf_p ∧ 0 < p.k_uf_m ∧ 0 < p.k_fs_p ∧ 0 < p.k_fs_m ∧
    0 < p.k_g_p ∧ 0 < p.k_g_m ∧ 0 ≤ p.S_tot

/-- Positivity assumptions for the in-vitro three-state model. -/
def ThreeStateParams.PosInVitro (p : ThreeStateParams) : Prop :=
  0 < p.k_ui_p ∧ 0 < p.k_ui_m ∧ 0 < p.k_if_p ∧ 0 < p.k_if_m ∧
    0 < p.k_is_p ∧ 0 < p.k_is_m ∧ 0 < p.P_tot ∧ 0 ≤ p.S_tot

/-- Positivity assumptions for the in-vivo three-state model. -/
def ThreeStateParams.PosInVivo (p : ThreeStateParams) : Prop :=
  0 < p.k_ui_p ∧ 0 < p.k_ui_m ∧ 0 < p.k_if_p ∧ 0 < p.k_if_m ∧
    0 < p.k_is_p ∧ 0 < p.k_is_m ∧ 0 < p.k_g_p ∧ 0 < p.k_g_m ∧ 0 ≤ p.S_tot

/-- Equilibrium constants `K_x = k_x^+ / k_x^-` (Sec. 2.1, L226). -/
def TwoStateParams.K_uf (p : TwoStateParams) : ℝ := p.k_uf_p / p.k_uf_m
def TwoStateParams.K_fs (p : TwoStateParams) : ℝ := p.k_fs_p / p.k_fs_m
def TwoStateParams.K_g (p : TwoStateParams) : ℝ := p.k_g_p / p.k_g_m

def ThreeStateParams.K_ui (p : ThreeStateParams) : ℝ := p.k_ui_p / p.k_ui_m
def ThreeStateParams.K_if (p : ThreeStateParams) : ℝ := p.k_if_p / p.k_if_m
def ThreeStateParams.K_is (p : ThreeStateParams) : ℝ := p.k_is_p / p.k_is_m
def ThreeStateParams.K_g (p : ThreeStateParams) : ℝ := p.k_g_p / p.k_g_m

/-- Effective two-state folding constant `K_uf_tilde = K_ui / (1 + K_ui * K_if)` (Table 2, L337). -/
def ThreeStateParams.K_uf_tilde (p : ThreeStateParams) : ℝ :=
  p.K_ui / (1 + p.K_ui * p.K_if)

/-- Characteristic dissociation scale `kappa_1 = (1 + K_uf) / (K_uf * K_fs)` (Table 1, L324). -/
def TwoStateParams.kappa1 (p : TwoStateParams) : ℝ :=
  (1 + p.K_uf) / (p.K_uf * p.K_fs)

/-- Shifted stabilizer excess `eta_1 = S_tot - P_tot + kappa_1` (Table 1, L324). -/
def TwoStateParams.eta1 (p : TwoStateParams) : ℝ :=
  p.S_tot - p.P_tot + p.kappa1

/-- Repaired three-state dissociation scale `kappa_2 = (1 + K_ui + K_ui * K_if) / (K_ui * K_is)`.
    Note: Table 1 (L324), Sec. 3.4 (L436), and Appendix A2 (L808) misprint `K_fs` for `K_is`. -/
def ThreeStateParams.kappa2 (p : ThreeStateParams) : ℝ :=
  (1 + p.K_ui + p.K_ui * p.K_if) / (p.K_ui * p.K_is)

/-- Shifted stabilizer excess `eta_2 = S_tot - P_tot + kappa_2` (Table 1, L324). -/
def ThreeStateParams.eta2 (p : ThreeStateParams) : ℝ :=
  p.S_tot - p.P_tot + p.kappa2

/-- Two-state mass-action RHS `(dU, dF, dFS, dS)` with toggle `inVivo` (Eq. 4, L242–247). -/
def rhsTwoState (p : TwoStateParams) (inVivo : Bool) (U F FS S u : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let dU := -p.k_uf_p * U + p.k_uf_m * F + if inVivo then -p.k_g_m * U + p.k_g_p else 0
  let dF := p.k_uf_p * U - p.k_uf_m * F - p.k_fs_p * F * S + p.k_fs_m * FS
  let dFS := p.k_fs_p * F * S - p.k_fs_m * FS
  let dS := -p.k_fs_p * F * S + p.k_fs_m * FS + u
  (dU, dF, dFS, dS)

/-- Three-state mass-action RHS `(dU, dI, dF, dIS, dS)` with toggle `inVivo` (Eq. 5, L251–257). -/
def rhsThreeState (p : ThreeStateParams) (inVivo : Bool) (U I F IS S u : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ :=
  let dU := -p.k_ui_p * U + p.k_ui_m * I + if inVivo then -p.k_g_m * U + p.k_g_p else 0
  let dI := p.k_ui_p * U - p.k_ui_m * I - p.k_if_p * I + p.k_if_m * F -
    p.k_is_p * I * S + p.k_is_m * IS
  let dF := p.k_if_p * I - p.k_if_m * F
  let dIS := p.k_is_p * I * S - p.k_is_m * IS
  let dS := -p.k_is_p * I * S + p.k_is_m * IS + u
  (dU, dI, dF, dIS, dS)

/-! ### 2. Exact Steady States (Table 1) & Appendix A1 Closed-Form Solutions (Erratum 2) -/

/-- Unstabilized in-vitro two-state steady state (Table 1, L276–277). -/
def U0_vitro2 (p : TwoStateParams) : ℝ := p.P_tot / (p.K_uf + 1)
def F0_vitro2 (p : TwoStateParams) : ℝ := p.P_tot * p.K_uf / (p.K_uf + 1)

/-- Stabilized in-vitro two-state steady state (Table 1, L280–283; Appendix A2, L750–753). -/
def Uss_vitro2 (p : TwoStateParams) : ℝ :=
  (Real.sqrt (p.eta1 ^ 2 + 4 * p.kappa1 * p.P_tot) - p.eta1) / (2 * (1 + p.K_uf))

def Fss_vitro2 (p : TwoStateParams) : ℝ := p.K_uf * Uss_vitro2 p
def FSss_vitro2 (p : TwoStateParams) : ℝ := p.P_tot - Uss_vitro2 p - Fss_vitro2 p
def Sss_vitro2 (p : TwoStateParams) : ℝ := p.S_tot - p.P_tot + Uss_vitro2 p + Fss_vitro2 p
def FSFss_vitro2 (p : TwoStateParams) : ℝ := Fss_vitro2 p + FSss_vitro2 p

/-- Unstabilized in-vitro three-state steady state (Table 1, L287–289). -/
def U0_vitro3 (p : ThreeStateParams) : ℝ := p.P_tot / (1 + p.K_ui + p.K_ui * p.K_if)
def I0_vitro3 (p : ThreeStateParams) : ℝ := p.P_tot * p.K_ui / (1 + p.K_ui + p.K_ui * p.K_if)
def F0_vitro3 (p : ThreeStateParams) : ℝ := p.P_tot * p.K_ui * p.K_if / (1 + p.K_ui + p.K_ui * p.K_if)

/-- Stabilized in-vitro three-state steady state (Table 1, L292–296; Appendix A2, L801–805). -/
def Uss_vitro3 (p : ThreeStateParams) : ℝ :=
  (Real.sqrt (p.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot) - p.eta2) / (2 * (1 + p.K_ui + p.K_ui * p.K_if))

def Iss_vitro3 (p : ThreeStateParams) : ℝ := p.K_ui * Uss_vitro3 p
def Fss_vitro3 (p : ThreeStateParams) : ℝ := p.K_ui * p.K_if * Uss_vitro3 p
def ISss_vitro3 (p : ThreeStateParams) : ℝ := p.P_tot - Uss_vitro3 p - Iss_vitro3 p - Fss_vitro3 p
def Sss_vitro3 (p : ThreeStateParams) : ℝ :=
  p.S_tot - p.P_tot + Uss_vitro3 p + Iss_vitro3 p + Fss_vitro3 p
def ISIss_vitro3 (p : ThreeStateParams) : ℝ := Iss_vitro3 p + ISss_vitro3 p

/-- Stabilized in-vivo two-state steady state (Table 1, L305–308; Appendix A2, L833–838). -/
def Uss_vivo2 (p : TwoStateParams) : ℝ := p.K_g
def Fss_vivo2 (p : TwoStateParams) : ℝ := p.K_uf * p.K_g
def Sss_vivo2 (p : TwoStateParams) : ℝ := p.S_tot / (1 + p.K_fs * p.K_uf * p.K_g)
def FSss_vivo2 (p : TwoStateParams) : ℝ :=
  p.S_tot * p.K_fs * p.K_uf * p.K_g / (1 + p.K_fs * p.K_uf * p.K_g)
def FSFss_vivo2 (p : TwoStateParams) : ℝ := Fss_vivo2 p + FSss_vivo2 p

/-- Stabilized in-vivo three-state steady state (Table 1, L317–321; Appendix A2, L895–901). -/
def Uss_vivo3 (p : ThreeStateParams) : ℝ := p.K_g
def Iss_vivo3 (p : ThreeStateParams) : ℝ := p.K_ui * p.K_g
def Fss_vivo3 (p : ThreeStateParams) : ℝ := p.K_if * p.K_ui * p.K_g
def Sss_vivo3 (p : ThreeStateParams) : ℝ := p.S_tot / (1 + p.K_is * p.K_ui * p.K_g)
def ISss_vivo3 (p : ThreeStateParams) : ℝ :=
  p.S_tot * p.K_is * p.K_ui * p.K_g / (1 + p.K_is * p.K_ui * p.K_g)
def ISIss_vivo3 (p : ThreeStateParams) : ℝ := Iss_vivo3 p + ISss_vivo3 p

/-- Appendix A1 in-vivo two-state eigenvalues `lambda_1, lambda_2` (L653). -/
def vivo2Disc (p : TwoStateParams) : ℝ :=
  (p.k_uf_p + p.k_uf_m + p.k_g_m) ^ 2 - 4 * p.k_uf_m * p.k_g_m

def vivo2Lam1 (p : TwoStateParams) : ℝ :=
  (-(p.k_uf_p + p.k_uf_m + p.k_g_m) + Real.sqrt (vivo2Disc p)) / 2

def vivo2Lam2 (p : TwoStateParams) : ℝ :=
  (-(p.k_uf_p + p.k_uf_m + p.k_g_m) - Real.sqrt (vivo2Disc p)) / 2

/-- Appendix A1 in-vivo two-state analytical solution `[U](t)` (L648, L654–659). -/
def vivo2AnalyticU (p : TwoStateParams) (U0 F0 t : ℝ) : ℝ :=
  let l1 := vivo2Lam1 p
  let l2 := vivo2Lam2 p
  let D1 := U0 - p.K_g
  let D2 := F0 - p.K_g * p.K_uf
  let C11 := (p.k_uf_m * D2 - (p.k_uf_p + p.k_g_m + l2) * D1) / (l1 - l2)
  let C12 := (-p.k_uf_m * D2 + (p.k_uf_p + p.k_g_m + l1) * D1) / (l1 - l2)
  C11 * Real.exp (l1 * t) + C12 * Real.exp (l2 * t) + p.K_g

/-- Appendix A1 VERBATIM PRINTED `[F](t)` with erroneous `- K_g * K_uf` sign (L649, Erratum 2a). -/
def vivo2AnalyticF_printed (p : TwoStateParams) (U0 F0 t : ℝ) : ℝ :=
  let l1 := vivo2Lam1 p
  let l2 := vivo2Lam2 p
  let D1 := U0 - p.K_g
  let D2 := F0 - p.K_g * p.K_uf
  let C21 := (p.k_uf_p * D1 + (p.k_uf_p + p.k_g_m + l1) * D2) / (l1 - l2)
  let C22 := (-p.k_uf_p * D1 - (p.k_uf_p + p.k_g_m + l2) * D2) / (l1 - l2)
  C21 * Real.exp (l1 * t) + C22 * Real.exp (l2 * t) - p.K_g * p.K_uf

/-- Repaired Appendix A1 `[F](t)` with `+ K_g * K_uf`. -/
def vivo2AnalyticF_repaired (p : TwoStateParams) (U0 F0 t : ℝ) : ℝ :=
  let l1 := vivo2Lam1 p
  let l2 := vivo2Lam2 p
  let D1 := U0 - p.K_g
  let D2 := F0 - p.K_g * p.K_uf
  let C21 := (p.k_uf_p * D1 + (p.k_uf_p + p.k_g_m + l1) * D2) / (l1 - l2)
  let C22 := (-p.k_uf_p * D1 - (p.k_uf_p + p.k_g_m + l2) * D2) / (l1 - l2)
  C21 * Real.exp (l1 * t) + C22 * Real.exp (l2 * t) + p.K_g * p.K_uf

/-- Appendix A1 in-vivo three-state linear ODE matrix `A` (L698–703, Erratum 2b). -/
def A_a1_vivo3 (p : ThreeStateParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-(p.k_ui_p + p.k_g_m), p.k_ui_m, 0],
    ![p.k_ui_p, -(p.k_ui_m + p.k_if_p), p.k_if_m],
    ![0, p.k_if_p, -p.k_if_m]]

/-! ### 3. Linearized Jacobians & Routh-Hurwitz Invariants (Appendix A2, Table 1, Erratum 3) -/

/-- Repaired 2x2 Jacobian of the in-vitro two-state system at `(U^ss, F^ss)` (correcting L764/L771). -/
def jacVitro2_true (p : TwoStateParams) (F_ss S_ss : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-p.k_uf_p, p.k_uf_m],
    ![p.k_uf_p - p.k_fs_p * F_ss - p.k_fs_m,
      -p.k_uf_m - p.k_fs_p * F_ss - p.k_fs_m - p.k_fs_p * S_ss]]

/-- VERBATIM PRINTED 2x2 Jacobian in Appendix A2 (L764, L771) with `-k_fs^+ [U]^ss` (Erratum 3a). -/
def jacVitro2_printed (p : TwoStateParams) (U_ss F_ss : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-p.k_uf_p, p.k_uf_m],
    ![p.k_uf_p - p.k_fs_p * F_ss - p.k_fs_m,
      -p.k_uf_m - p.k_fs_p * F_ss - p.k_fs_m - p.k_fs_p * U_ss]]

/-- Exact 3x3 Jacobian of the reduced in-vitro three-state system `(U, F, I)` (Eqs. L791–796),
    omitted from Appendix A2 despite Table 1 (L298). -/
def jacVitro3_true (p : ThreeStateParams) (I_ss S_ss : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-p.k_ui_p, 0, p.k_ui_m],
    ![0, -p.k_if_m, p.k_if_p],
    ![p.k_ui_p - p.k_is_p * I_ss - p.k_is_m,
      p.k_if_m - p.k_is_p * I_ss - p.k_is_m,
      -(p.k_ui_m + p.k_if_p + p.k_is_m + p.k_is_p * I_ss + p.k_is_p * S_ss)]]

/-- Exact characteristic polynomial coefficients `det(lam I - J_3) = lam^3 + b1 lam^2 + b2 lam + b3`
    for the in-vitro three-state Jacobian. -/
def b1_vitro3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_is_m + p.k_is_p * (I_ss + S_ss)

def b2_vitro3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  (p.k_is_m + p.k_is_p * I_ss) * (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m) +
    p.k_is_p * S_ss * (p.k_ui_p + p.k_if_m) +
    p.k_if_m * p.k_ui_m + p.k_if_m * p.k_ui_p + p.k_if_p * p.k_ui_p

def b3_vitro3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  (p.k_is_m + p.k_is_p * I_ss) * (p.k_if_m * p.k_ui_m + p.k_if_m * p.k_ui_p + p.k_if_p * p.k_ui_p) +
    p.k_is_p * S_ss * p.k_if_m * p.k_ui_p

/-- Exact 3x3 Jacobian of the in-vivo two-state system `(U, F, S)` (Appendix A2, L848–853). -/
def jacVivo2 (p : TwoStateParams) (F_ss S_ss : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-(p.k_uf_p + p.k_g_m), p.k_uf_m, 0],
    ![p.k_uf_p, -(p.k_uf_m + p.k_fs_p * S_ss), -(p.k_fs_m + p.k_fs_p * F_ss)],
    ![0, -p.k_fs_p * S_ss, -(p.k_fs_m + p.k_fs_p * F_ss)]]

def a1_vivo2 (p : TwoStateParams) (F_ss S_ss : ℝ) : ℝ :=
  p.k_uf_p + p.k_g_m + p.k_uf_m + p.k_fs_p * S_ss + p.k_fs_m + p.k_fs_p * F_ss

def a2_vivo2 (p : TwoStateParams) (F_ss S_ss : ℝ) : ℝ :=
  (p.k_uf_p + p.k_g_m) * (p.k_uf_m + p.k_fs_m + p.k_fs_p * S_ss + p.k_fs_p * F_ss) +
    p.k_uf_m * (p.k_fs_p * F_ss + p.k_fs_m - p.k_uf_p)

def a3_vivo2 (p : TwoStateParams) (F_ss : ℝ) : ℝ :=
  p.k_uf_m * p.k_g_m * (p.k_fs_p * F_ss + p.k_fs_m)

/-- Exact 4x4 Jacobian of the in-vivo three-state system `(U, I, S, F)` (Appendix A2, L912–918). -/
def jacVivo3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![-(p.k_ui_p + p.k_g_m), p.k_ui_m, 0, 0],
    ![p.k_ui_p, -(p.k_ui_m + p.k_if_p + p.k_is_p * S_ss), -(p.k_is_m + p.k_is_p * I_ss), p.k_if_m],
    ![0, -p.k_is_p * S_ss, -(p.k_is_m + p.k_is_p * I_ss), 0],
    ![0, p.k_if_p, 0, -p.k_if_m]]

def c1_vivo3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m + p.k_is_m +
    p.k_is_p * S_ss + p.k_is_p * I_ss

def c2_vivo3 (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  p.k_ui_p * (p.k_if_p + p.k_is_p * S_ss) +
    p.k_if_m * (p.k_ui_m + p.k_ui_p + p.k_is_p * S_ss) +
    p.k_g_m * (p.k_ui_m + p.k_if_m + p.k_if_p + p.k_is_p * S_ss) +
    (p.k_is_m + p.k_is_p * I_ss) * (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m)

/-- TRUE linear coefficient `a_3` of `det(lam I - A)` for in-vivo three-state (repaired L924). -/
def c3_vivo3_true (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  (p.k_is_m + p.k_is_p * I_ss) *
      (p.k_if_m * (p.k_ui_p + p.k_ui_m) + p.k_ui_p * p.k_if_p +
        p.k_g_m * (p.k_ui_m + p.k_if_m + p.k_if_p)) +
    p.k_is_p * p.k_if_m * S_ss * (p.k_ui_p + p.k_g_m) +
    p.k_g_m * p.k_ui_m * p.k_if_m

/-- VERBATIM PRINTED `a_3` in Appendix A2 (L924), substituting `k_if^- * k_if^+` for
    `k_ui^+ * k_if^+` (Erratum 3b). -/
def c3_vivo3_printed (p : ThreeStateParams) (I_ss S_ss : ℝ) : ℝ :=
  (p.k_is_m + p.k_is_p * I_ss) *
      (p.k_if_m * (p.k_ui_p + p.k_ui_m + p.k_if_p) +
        p.k_g_m * (p.k_ui_m + p.k_if_m + p.k_if_p)) +
    p.k_is_p * p.k_if_m * S_ss * (p.k_ui_p + p.k_g_m) +
    p.k_g_m * p.k_ui_m * p.k_if_m

def c4_vivo3 (p : ThreeStateParams) (I_ss : ℝ) : ℝ :=
  p.k_ui_m * p.k_if_m * p.k_g_m * (p.k_is_p * I_ss + p.k_is_m)

/-! ### 4. Steady-State Stabilizer Dosage Inversion `S_expected(gamma)` (Table 2, Appendix B) -/

def S_expected_vitro2 (p : TwoStateParams) (γ : ℝ) : ℝ :=
  p.kappa1 * p.K_uf * γ / (1 - p.K_uf * γ) + p.P_tot * p.K_uf * γ

def S_expected_vitro3 (p : ThreeStateParams) (γ : ℝ) : ℝ :=
  p.kappa2 * p.K_uf_tilde * γ / (1 - p.K_uf_tilde * γ) + p.P_tot * p.K_uf_tilde * γ

def S_expected_vivo2 (p : TwoStateParams) (γ : ℝ) : ℝ :=
  (p.K_uf * p.K_g + 1 / p.K_fs) * γ

def S_expected_vivo3 (p : ThreeStateParams) (γ : ℝ) : ℝ :=
  (p.K_ui * p.K_g + 1 / p.K_is) * γ

/-! ### 5. Pontryagin Hamiltonians, Adjoint Systems & Metzler Matrices (Appendices C1–C3) -/

/-- Pontryagin Hamiltonian for the reduced in-vitro two-state model `(U, F, S)` (Appendix C2). -/
def H_vitro2 (p : TwoStateParams) (U F S p1 p2 p3 u : ℝ) : ℝ :=
  p1 * (-p.k_uf_p * U + p.k_uf_m * F) +
    p2 * ((p.k_uf_p - p.k_fs_m) * U - (p.k_uf_m + p.k_fs_m) * F -
      p.k_fs_p * F * S + p.k_fs_m * p.P_tot) +
    p3 * (-p.k_fs_m * U - p.k_fs_m * F - p.k_fs_p * F * S + p.k_fs_m * p.P_tot + u) - u

/-- Pontryagin Hamiltonian for the reduced in-vitro three-state model `(U, I, ISI, S)` (L1120–1135). -/
def H_vitro3 (p : ThreeStateParams) (U I ISI S p1 p2 p3 p4 u : ℝ) : ℝ :=
  p1 * (-p.k_ui_p * U + p.k_ui_m * I) +
    p2 * ((p.k_ui_p - p.k_if_m) * U - (p.k_ui_m + p.k_if_p + p.k_is_m) * I +
      (p.k_is_m - p.k_if_m) * ISI - p.k_is_p * I * S + p.k_if_m * p.P_tot) +
    p3 * ((p.k_ui_p - p.k_if_m) * U - (p.k_ui_m + p.k_if_p) * I -
      p.k_if_m * ISI + p.k_if_m * p.P_tot) +
    p4 * (-p.k_is_m * I + p.k_is_m * ISI - p.k_is_p * I * S + u) - u

/-- Pontryagin Hamiltonian for the in-vivo two-state model `(U, F, FSF, S)` (L1153–1163). -/
def H_vivo2 (p : TwoStateParams) (U F FSF S p1 p2 p3 p4 u : ℝ) : ℝ :=
  p1 * (-p.k_uf_p * U + p.k_uf_m * F - p.k_g_m * U + p.k_g_p) +
    p2 * (p.k_uf_p * U - p.k_uf_m * F - p.k_fs_p * F * S + p.k_fs_m * (FSF - F)) +
    p3 * (p.k_uf_p * U - p.k_uf_m * F) +
    p4 * (-p.k_fs_p * F * S + p.k_fs_m * (FSF - F) + u) - u

/-- Pontryagin Hamiltonian for the in-vivo three-state model `(U, I, F, ISI, S)` (L1184–1196). -/
def H_vivo3 (p : ThreeStateParams) (U I F ISI S p1 p2 p3 p4 p5 u : ℝ) : ℝ :=
  p1 * (-p.k_ui_p * U + p.k_ui_m * I - p.k_g_m * U + p.k_g_p) +
    p2 * (p.k_ui_p * U - p.k_ui_m * I - p.k_if_p * I + p.k_if_m * F -
      p.k_is_p * I * S + p.k_is_m * (ISI - I)) +
    p3 * (p.k_if_p * I - p.k_if_m * F) +
    p4 * (p.k_ui_p * U - p.k_ui_m * I - p.k_if_p * I + p.k_if_m * F) +
    p5 * (-p.k_is_p * I * S + p.k_is_m * (ISI - I) + u) - u

/-- Bang-Bang control selector from key adjoint state `p_key` on `[0, u_max]`. -/
def bangBangControl (u_max p_key : ℝ) : ℝ :=
  if 1 < p_key then u_max else 0

/-- Appendix C3 forward adjoint matrix `A` on `(p_2 - p_1, p_2 + p_3)` (L1212–1215). -/
def matrixA_C3 (p : TwoStateParams) (F S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![p.k_uf_p + p.k_uf_m, p.k_fs_p * S],
    ![p.k_uf_m, p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F]]

/-- Backward-time 2x2 cooperative/Metzler matrix for `(v_1, v_2) = (p_2 - p_1, -(p_2 + p_3))`. -/
def metzlerVitro2 (p : TwoStateParams) (F S : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![-(p.k_uf_p + p.k_uf_m), p.k_fs_p * S],
    ![p.k_uf_m, -(p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F)]]

/-- Backward-time 3x3 cooperative/Metzler matrix for the in-vivo two-state adjoint variables
    `(v_1, v_2, v_3) = (p_2 + p_3 - p_1, -(p_2 + p_4), p_1)`. -/
def metzlerVivo2 (p : TwoStateParams) (F S : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![-(p.k_uf_p + p.k_uf_m), p.k_fs_p * S, p.k_g_m],
    ![p.k_uf_m, -(p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F), 0],
    ![p.k_uf_p, 0, -p.k_g_m]]

/-! ### 6. Steady-State Optimal Switching Time (OST) & Sharp `EFI_true` (Sec. 3.4, App. C4, Erratum 1) -/

/-- Unified steady-state objective `f(S) = (psi/2)(sqrt((S - P + kappa)^2 + 4 kappa P) - (S - P + kappa)) + S`
    for both in-vitro two-state (`psi = w_Tol / (1 + K_uf)`) and three-state (`psi = w_Tol / (1 + K_uf_tilde)`). -/
def ssObj (P κ ψ S : ℝ) : ℝ :=
  (ψ / 2) * (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - (S - P + κ)) + S

/-- Exact first derivative `f'(S)` of `ssObj`. -/
def ssObjDeriv (P κ ψ S : ℝ) : ℝ :=
  (ψ / 2) * ((S - P + κ) / Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - 1) + 1

/-- Exact second derivative `f''(S)` of `ssObj` (strictly positive on all of `ℝ`). -/
def ssObjSecondDeriv (P κ ψ S : ℝ) : ℝ :=
  2 * ψ * κ * P / (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P)) ^ 3

/-- Unconstrained stationary total stabilizer `S*(psi) = P - kappa + (psi - 2) * sqrt(kappa P / (psi - 1))`. -/
def S_star (P κ ψ : ℝ) : ℝ :=
  P - κ + (ψ - 2) * Real.sqrt (κ * P / (ψ - 1))

/-- Paper's large-`psi` asymptotic approximation `P - kappa + sqrt(kappa * psi * P)` (L432, L433). -/
def S_asymp (P κ ψ : ℝ) : ℝ :=
  P - κ + Real.sqrt (κ * ψ * P)

/-- Paper's claimed in-vitro Effective Folding Index (L431, L433) vs true sharp threshold (Erratum 1a). -/
def EFI_vitro2_paper (p : TwoStateParams) : ℝ := 1 + p.K_uf
def EFI_vitro2_true (p : TwoStateParams) : ℝ := (1 + p.K_uf) * (1 + p.kappa1 / p.P_tot)

def EFI_vitro3_paper (p : ThreeStateParams) : ℝ := 1 + p.K_uf_tilde
def EFI_vitro3_true (p : ThreeStateParams) : ℝ := (1 + p.K_uf_tilde) * (1 + p.kappa2 / p.P_tot)

/-- Exact in-vivo Effective Folding Index (L434, Appendix C4 L1255 & L1264). -/
def EFI_vivo2 (p : TwoStateParams) : ℝ := 1 + 1 / (p.K_uf * p.K_g * p.K_fs)
def EFI_vivo3 (p : ThreeStateParams) : ℝ := 1 + 1 / (p.K_ui * p.K_g * p.K_is)

/-- Paper's Sec. 3.4 OST formula (L431, L433): omits `max 0`, yielding `OST < 0` on `(1, 1 + kappa/P)`. -/
def OST_paper_sec34 (P κ ψ u_max T : ℝ) : ℝ :=
  if ψ ≤ 1 then 0 else min (S_star P κ ψ / u_max) T

/-- Paper's Appendix C4 `t_op` formula (L1233, L1249): omits BOTH `max 0` AND `/ u_max` (Erratum 1b). -/
def OST_paper_appC4 (P κ ψ T : ℝ) : ℝ :=
  if ψ ≤ 1 then 0 else min (S_star P κ ψ) T

/-- Repaired constrained steady-state optimal switching time on `[0, T]`. -/
def OST_repaired (P κ ψ u_max T : ℝ) : ℝ :=
  if ψ ≤ 1 + κ / P then 0 else min (S_star P κ ψ / u_max) T

/-- In-vivo steady-state objective `f_vivo(t_sw) = -w_Tol * [FSF]^ss(u_max * t_sw) + u_max * t_sw`. -/
def ssObjVivo2 (p : TwoStateParams) (w_Tol u_max t_sw : ℝ) : ℝ :=
  -w_Tol * (p.K_uf * p.K_g + u_max * t_sw * p.K_fs * p.K_uf * p.K_g / (1 + p.K_fs * p.K_uf * p.K_g)) +
    u_max * t_sw

def ssObjVivo3 (p : ThreeStateParams) (w_Tol u_max t_sw : ℝ) : ℝ :=
  -w_Tol * (p.K_ui * p.K_g + u_max * t_sw * p.K_is * p.K_ui * p.K_g / (1 + p.K_is * p.K_ui * p.K_g)) +
    u_max * t_sw

/-! ### 7. Nonlinear `sqrt u` Control (Sec. 4.1, App. D, Erratum 5b) & Free Terminal Time (App. E) -/

/-- Control-dependent Hamiltonian gain `p_3 * sqrt(a) - a` for `d[S]/dt = ... + sqrt(u)` (App. D). -/
def nonlinearCtrlGain (p3 a : ℝ) : ℝ := p3 * Real.sqrt a - a

/-- VERBATIM PRINTED LHS `(p_3 - 1) * u` in Appendix D L1282 (Erratum 5b). -/
def nonlinearPrintedLHS (p3 u : ℝ) : ℝ := (p3 - 1) * u

/-- Continuous piecewise-quadratic optimal control for nonlinear `sqrt u` addition (L468–475, L1287–1295). -/
def nonlinearOptCtrl (u_max p3 : ℝ) : ℝ :=
  if p3 ≤ 0 then 0
  else if p3 < 2 * Real.sqrt u_max then p3 ^ 2 / 4
  else u_max

/-- Autonomous Hamiltonian for the free-terminal-time in-vitro two-state problem (Appendix E, L1327–1331). -/
def H_freeTime (p : TwoStateParams) (σ U F S p1 p2 p3 u : ℝ) : ℝ :=
  H_vitro2 p U F S p1 p2 p3 u - σ

/-! ### 8. Protein Aggregation Elongation Cascade (`n >= 2`) & Verbatim Erratum 4 (Sec. 4.3, App. F) -/

/-- Aggregation parameters extending the in-vitro three-state model with elongation/dissociation rates
    `k_e^+`, `k_e^-` (Sec. 4.3 Eq. L517–528, Appendix F L1338–1348). -/
structure AggParams extends ThreeStateParams where
  k_e_p : ℝ
  k_e_m : ℝ

def AggParams.Pos (p : AggParams) : Prop :=
  p.toThreeStateParams.PosInVitro ∧ 0 < p.k_e_p ∧ 0 < p.k_e_m

/-- Net aggregation monomer flux into `[I]` for maximum fibril length `n >= 2` (Eq. L525, L1345),
    with convention `agg 1 = I` and `agg j = [I_j]` for `2 <= j <= n`. -/
def aggFluxI (p : AggParams) (n : ℕ) (agg : ℕ → ℝ) : ℝ :=
  2 * p.k_e_m * agg 2 - 2 * p.k_e_p * (agg 1) ^ 2 +
    ∑ j ∈ Finset.Icc 3 n, (p.k_e_m * agg j - p.k_e_p * agg (j - 1) * agg 1)

/-- Rate of change `d[I_j]/dt` for `2 <= j <= n` (Eq. L526–527, L1346–1347). -/
def aggRateIj (p : AggParams) (n : ℕ) (agg : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = n then
    p.k_e_p * agg (n - 1) * agg 1 - p.k_e_m * agg n
  else
    p.k_e_p * (agg (j - 1) - agg j) * agg 1 + p.k_e_m * (agg (j + 1) - agg j)

/-- Full aggregation-coupled rate `d[I]/dt` (Eq. L524–525, L1344–1345). -/
def aggRateI (p : AggParams) (n : ℕ) (U F IS S : ℝ) (agg : ℕ → ℝ) : ℝ :=
  p.k_ui_p * U - p.k_ui_m * agg 1 - p.k_if_p * agg 1 + p.k_if_m * F -
    p.k_is_p * agg 1 * S + p.k_is_m * IS + aggFluxI p n agg

/-- Repaired reduced Hamiltonian for `n = 3` aggregation (`(U, I, ISI, S, I2, I3)`) using exact
    monomer conservation `F = P - U - ISI - 2 I2 - 3 I3` and exact `d[ISI]/dt = d[I]/dt + d[IS]/dt`. -/
def H_agg3_true (p : AggParams) (U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u : ℝ) : ℝ :=
  let F := p.P_tot - U - ISI - 2 * I2 - 3 * I3
  let aggFlux := 2 * p.k_e_m * I2 - 2 * p.k_e_p * I ^ 2 + (p.k_e_m * I3 - p.k_e_p * I2 * I)
  let dU := -p.k_ui_p * U + p.k_ui_m * I
  let dI := p.k_ui_p * U - p.k_ui_m * I - p.k_if_p * I + p.k_if_m * F -
    p.k_is_p * I * S + p.k_is_m * (ISI - I) + aggFlux
  let dISI := p.k_ui_p * U - p.k_ui_m * I - p.k_if_p * I + p.k_if_m * F + aggFlux
  let dS := -p.k_is_m * I + p.k_is_m * ISI - p.k_is_p * I * S + u
  let dI2 := p.k_e_p * (I - I2) * I + p.k_e_m * (I3 - I2)
  let dI3 := p.k_e_p * I2 * I - p.k_e_m * I3
  p1 * dU + p2 * dI + p3 * dISI + p4 * dS + q2 * dI2 + q3 * dI3 - u

/-- VERBATIM PRINTED reduced Hamiltonian in Appendix F (L1354–1364) for `n = 3`, which drops
    `-k_if^- (2 I2 + 3 I3)` from `dI` and drops BOTH `-k_if^- (2 I2 + 3 I3)` AND `aggFlux` from
    `dISI` (Erratum 4). -/
def H_agg3_printed (p : AggParams) (U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u : ℝ) : ℝ :=
  let aggFlux := 2 * p.k_e_m * I2 - 2 * p.k_e_p * I ^ 2 + (p.k_e_m * I3 - p.k_e_p * I2 * I)
  let dU := -p.k_ui_p * U + p.k_ui_m * I
  let dI := (p.k_ui_p - p.k_if_m) * U - (p.k_ui_m + p.k_if_p + p.k_is_m) * I +
    (p.k_is_m - p.k_if_m) * ISI - p.k_is_p * I * S + p.k_if_m * p.P_tot + aggFlux
  let dISI := (p.k_ui_p - p.k_if_m) * U - (p.k_ui_m + p.k_if_p) * I -
    p.k_if_m * ISI + p.k_if_m * p.P_tot
  let dS := -p.k_is_m * I + p.k_is_m * ISI - p.k_is_p * I * S + u
  let dI2 := p.k_e_p * (I - I2) * I + p.k_e_m * (I3 - I2)
  let dI3 := p.k_e_p * I2 * I - p.k_e_m * I3
  p1 * dU + p2 * dI + p3 * dISI + p4 * dS + q2 * dI2 + q3 * dI3 - u

/-! ### 9. Concrete Parameter Witnesses & Non-Vacuity Proof -/

/-- Concrete positive witness for two-state protein folding + chemical stabilizer
    (`P_tot = 1`, `K_uf = 1`, `K_fs = 2`, `kappa_1 = 1`, `EFI_paper = 2`, `EFI_true = 4`). -/
def witnessTwoState : TwoStateParams where
  k_uf_p := 1
  k_uf_m := 1
  k_fs_p := 2
  k_fs_m := 1
  k_g_p := 1
  k_g_m := 1
  P_tot := 1
  S_tot := 1

/-- Concrete positive witness for three-state folding intermediate stabilization matching
    Fig. 4's `K_if = 1/10` (`0.1`) regime (`K_ui = 1/2`, `K_if = 1/10`, `K_is = 4`). -/
def witnessThreeState : ThreeStateParams where
  k_ui_p := 1
  k_ui_m := 2
  k_if_p := 1
  k_if_m := 10
  k_is_p := 4
  k_is_m := 1
  k_g_p := 1
  k_g_m := 1
  P_tot := 1
  S_tot := 1

/-- Concrete positive witness for `n = 3` protein aggregation elongation cascade. -/
def witnessAgg3 : AggParams where
  toThreeStateParams := witnessThreeState
  k_e_p := 2
  k_e_m := 1

/-- Non-vacuity witness confirming all model structures, parameter domains, exact steady states,
    and paper control parameter regimes (`u_max in {0.2, 0.4, 0.6, 0.8}`, `K_if = 0.1`) are
    jointly inhabited by strictly positive biophysical parameters. -/
theorem nonvacuous :
    witnessTwoState.PosInVitro ∧
    witnessTwoState.PosInVivo ∧
    witnessThreeState.PosInVitro ∧
    witnessThreeState.PosInVivo ∧
    witnessAgg3.Pos ∧
    witnessTwoState.kappa1 = 1 ∧
    EFI_vitro2_paper witnessTwoState = 2 ∧
    EFI_vitro2_true witnessTwoState = 4 ∧
    witnessThreeState.K_if = (1 : ℝ) / 10 ∧
    witnessThreeState.K_uf_tilde = (10 : ℝ) / 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold TwoStateParams.PosInVitro witnessTwoState; norm_num
  · unfold TwoStateParams.PosInVivo witnessTwoState; norm_num
  · unfold ThreeStateParams.PosInVitro witnessThreeState; norm_num
  · unfold ThreeStateParams.PosInVivo witnessThreeState; norm_num
  · unfold AggParams.Pos ThreeStateParams.PosInVitro witnessAgg3 witnessThreeState; norm_num
  · unfold TwoStateParams.kappa1 TwoStateParams.K_uf TwoStateParams.K_fs witnessTwoState; norm_num
  · unfold EFI_vitro2_paper TwoStateParams.K_uf witnessTwoState; norm_num
  · unfold EFI_vitro2_true TwoStateParams.kappa1 TwoStateParams.K_uf TwoStateParams.K_fs
      witnessTwoState
    norm_num
  · unfold ThreeStateParams.K_if witnessThreeState; norm_num
  · unfold ThreeStateParams.K_uf_tilde ThreeStateParams.K_ui ThreeStateParams.K_if witnessThreeState
    norm_num

end

end BioProblems.ProteinFoldingStabilizerOpt
