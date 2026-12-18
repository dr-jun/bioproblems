import BioProblems.Statements.IzhikevichNeuronChaosBifurcation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic

/-!
# Formal Proofs for Chaotic Dynamics Analysis and Digital Hardware Design of the Izhikevich Neuron Model

Machine-verified Lean 4.33.1 + Mathlib proofs for Andabili, Nazari & Moosazadeh (2025),
*Scientific Reports* (`DOI:10.1038/s41598-025-01876-5`, `PMC12078685`), Eqs. (1)–(32) & Tables 1–3:

1. `solution_equilibria_and_saddle_node`: Exact quadratic reduction, saddle-node current `I_SN(b)`,
   non-existence above `I_SN`, unique fold/Bogdanov–Takens point at `I_SN`, two ordered branches
   below `I_SN`, and Tonic Spiking / Tonic Bursting witnesses.
2. `solution_jacobian_and_complete_stability_classification`: Exact trace & determinant,
   unconditional saddle property of the upper branch `v_+*`, exact eigenvalue discriminant
   factorization on `v_-*`, and Class I vs Class II excitability (`b ≤ a` vs `a < b`).
3. `solution_hopf_bifurcation_and_transversality`: Exact Andronov–Hopf current `I_H(a, b)`,
   purely imaginary eigenvalues `± i √(a(b - a))`, strict analytic transversality derivative
   `dτ/dI = 2 / (25 (b - a)) > 0`, and Tonic Spiking / Bursting instantiations.
4. `solution_subcritical_hopf_lyapunov_coefficient`: Exact quartic Poincaré–Lyapunov polynomial
   identity proving `L_1 = 1 / (2500 (b - a)) > 0` unconditionally for all `0 < a < b`
   (universal subcriticality of the Izhikevich Hopf bifurcation).
5. `solution_cordic_invariant_and_error_bound`: Exact loop invariant and uniform convergence
   error bound for the recursive linear-mode CORDIC multiplier, specialized to the paper's
   13-iteration `j ∈ [-6, +6]` approximation `|cordicIzhQuad v - 0.04 v^2| ≤ |v| / 1600`.
6. `solution_cordic_equilibrium_and_bifurcation_perturbation`: Rigorous perturbation bounds on
   the saddle-node threshold, equilibrium voltage branches, and Hopf voltage under any bounded
   CORDIC approximation error `|δ(v)| ≤ ε`, `|δ'(v)| ≤ η`.
7. `solution_euler_discretization_jury_and_neimark_sacker`: Exact Forward Euler Jacobian,
   Schur–Cohn/Jury stability invariants, proof that Euler always destabilizes strictly before
   continuous Hopf via a discrete Neimark–Sacker bifurcation `I_NS(h) < I_H`, exact closed-form
   shift, and `dt = 1/32` FPGA certification.
8. `solution_published_paper_errata_audit`: Machine-verified audit of five published mathematical
   errata in Andabili et al. (2025) (Eq. 21, Eq. 22, Hopf `±0.0663i` vs `±0.06i`, Table 2 sign
   and digit errors, and Table 3 Ref. 31 `CF3` 100-fold discrepancy).
-/

namespace BioProblems.IzhikevichNeuronChaosBifurcation

/-! ### Private algebraic helpers -/

private lemma eqDisc_eq_iSN_sub (P : IzhParams) :
    eqDisc P = (4 / 25 : ℝ) * (iSN P.b - P.Iapp) := by
  unfold eqDisc iSN
  ring

private lemma eqPoly_complete_square (P : IzhParams) (v : ℝ) :
    eqPoly P v = (1 / 25 : ℝ) * (v - vSN P.b) ^ 2 - (25 / 4 : ℝ) * eqDisc P := by
  unfold eqPoly vSN eqDisc
  ring

private lemma eqPoly_factor (P : IzhParams) (hD : 0 ≤ eqDisc P) (v : ℝ) :
    (1 / 25 : ℝ) * (v - vMinus P) * (v - vPlus P) = eqPoly P v := by
  unfold vMinus vPlus eqPoly
  have hsq : (Real.sqrt (eqDisc P)) ^ 2 = eqDisc P := Real.sq_sqrt hD
  have h1 :
      (1 / 25 : ℝ) *
        (v - (-(5 - P.b) - Real.sqrt (eqDisc P)) / (2 / 25 : ℝ)) *
        (v - (-(5 - P.b) + Real.sqrt (eqDisc P)) / (2 / 25 : ℝ)) =
      (1 / 25 : ℝ) * v ^ 2 + (5 - P.b) * v + (25 / 4 : ℝ) * ((5 - P.b) ^ 2 - (Real.sqrt (eqDisc P)) ^ 2) := by
    ring
  rw [h1, hsq]
  unfold eqDisc
  ring

private lemma trIzh_vMinus (P : IzhParams) :
    trIzh P (vMinus P) = (P.b - P.a) - Real.sqrt (eqDisc P) := by
  unfold trIzh vMinus
  ring

private lemma detIzh_vMinus (P : IzhParams) :
    detIzh P (vMinus P) = P.a * Real.sqrt (eqDisc P) := by
  unfold detIzh vMinus
  ring

private lemma detIzh_vPlus (P : IzhParams) :
    detIzh P (vPlus P) = -P.a * Real.sqrt (eqDisc P) := by
  unfold detIzh vPlus
  ring

private lemma cordicStep_invariant (k : ℤ) (x : ℝ) (st : ℝ × ℝ) :
    (cordicStep k x st).2 + x * (cordicStep k x st).1 = st.2 + x * st.1 := by
  unfold cordicStep
  split_ifs <;> ring

private lemma cordicLoop_invariant (m : ℤ) (steps : ℕ) (x : ℝ) (st : ℝ × ℝ) :
    (cordicLoop m steps x st).2 + x * (cordicLoop m steps x st).1 = st.2 + x * st.1 := by
  induction steps generalizing m st with
  | zero => simp [cordicLoop]
  | succ n ih =>
    simp only [cordicLoop]
    rw [ih, cordicStep_invariant]

private lemma cordicStep_abs_bound (k : ℤ) (x : ℝ) (st : ℝ × ℝ)
    (hw : |st.1| ≤ (2 : ℝ) ^ (1 - k)) :
    |(cordicStep k x st).1| ≤ (2 : ℝ) ^ (-k) := by
  unfold cordicStep
  have hpow : (2 : ℝ) ^ (1 - k) = 2 * (2 : ℝ) ^ (-k) := by
    rw [show (1 - k : ℤ) = 1 + (-k) by omega, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hpow] at hw
  have hle := abs_le.mp hw
  split_ifs with h0
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

private lemma cordicLoop_residual_bound (m : ℤ) (steps : ℕ) (x : ℝ) (st : ℝ × ℝ)
    (hw : |st.1| ≤ (2 : ℝ) ^ (1 - m)) :
    |(cordicLoop m steps x st).1| ≤ (2 : ℝ) ^ (1 - m - (steps : ℤ)) := by
  induction steps generalizing m st with
  | zero =>
    simpa [cordicLoop] using hw
  | succ n ih =>
    simp only [cordicLoop]
    have hstep : |(cordicStep m x st).1| ≤ (2 : ℝ) ^ (1 - (m + 1)) := by
      have h1 : (1 - (m + 1) : ℤ) = -m := by omega
      rw [h1]
      exact cordicStep_abs_bound m x st hw
    have hres := ih (m + 1) (cordicStep m x st) hstep
    have hexp : (1 - (m + 1) - (n : ℤ) : ℤ) = 1 - m - ((n + 1 : ℕ) : ℤ) := by omega
    rwa [hexp] at hres

/-! ### Solution 1: Equilibria, Saddle-Node Bifurcation & Bogdanov–Takens Point -/

/-- **Solution 1 (Equilibrium Classification & Saddle-Node Bifurcation, Eqs. 10–15, 20–21)**:
    For any Izhikevich parameter set `P` with `P.a > 0`:
    1. `(v, u)` is an equilibrium iff `u = b v` and `eqPoly P v = 0`.
    2. For `I_app > I_SN(b)` there is NO real equilibrium (spiking / blow-up regime).
    3. At `I_app = I_SN(b)` there is a unique degenerate fold equilibrium `(v_SN(b), b v_SN(b))`
       with `det(J) = 0` and `tr(J) = b - a` (Bogdanov–Takens double-zero iff `a = b`).
    4. For `I_app < I_SN(b)` there are exactly two distinct ordered equilibria
       `v_-*(P) < v_SN(b) < v_+*(P)`.
    5. Exact paper thresholds: `I_SN(0.2) = 4` (Tonic Spiking) and `I_SN(0.25) = 65/64`
       (Tonic Bursting), with exact Table 2 equilibria `(-65, -13)` and `(-55, -11)` at `I = 3`. -/
theorem solution_equilibria_and_saddle_node (P : IzhParams) (ha : 0 < P.a) :
    (∀ v u, IsEquilibrium P v u ↔ u = P.b * v ∧ eqPoly P v = 0) ∧
    (iSN P.b < P.Iapp → ∀ v u, ¬ IsEquilibrium P v u) ∧
    (P.Iapp = iSN P.b →
      (∀ v u, IsEquilibrium P v u ↔ v = vSN P.b ∧ u = P.b * vSN P.b) ∧
      detIzh P (vSN P.b) = 0 ∧
      trIzh P (vSN P.b) = P.b - P.a) ∧
    (P.Iapp < iSN P.b →
      IsEquilibrium P (vMinus P) (P.b * vMinus P) ∧
      IsEquilibrium P (vPlus P) (P.b * vPlus P) ∧
      vMinus P < vSN P.b ∧ vSN P.b < vPlus P ∧
      (∀ v u, IsEquilibrium P v u ↔
        (v = vMinus P ∧ u = P.b * vMinus P) ∨ (v = vPlus P ∧ u = P.b * vPlus P))) ∧
    (iSN (1 / 5) = 4 ∧ iSN (1 / 4) = 65 / 64 ∧
      vMinus (tonicSpikingParams 3) = -65 ∧ vPlus (tonicSpikingParams 3) = -55) := by
  have hchar : ∀ v u, IsEquilibrium P v u ↔ u = P.b * v ∧ eqPoly P v = 0 := by
    intro v u
    unfold IsEquilibrium rhsV rhsU eqPoly
    constructor
    · rintro ⟨hv, hu⟩
      have hu0 : P.b * v - u = 0 := (mul_eq_zero.mp hu).resolve_left (ne_of_gt ha)
      have hueq : u = P.b * v := by linarith
      refine ⟨hueq, ?_⟩
      rw [hueq] at hv
      linarith
    · rintro ⟨hueq, hpoly⟩
      refine ⟨?_, ?_⟩
      · rw [hueq]; linarith
      · rw [hueq]; ring
  refine ⟨hchar, ?_, ?_, ?_, ?_⟩
  · intro hgt v u heq
    have hpoly := ((hchar v u).mp heq).2
    have hD : eqDisc P < 0 := by
      rw [eqDisc_eq_iSN_sub]
      linarith
    have hsq := eqPoly_complete_square P v
    have hnn : 0 ≤ (v - vSN P.b) ^ 2 := sq_nonneg _
    nlinarith
  · intro hI
    have hD0 : eqDisc P = 0 := by
      rw [eqDisc_eq_iSN_sub, hI]
      ring
    refine ⟨?_, ?_, ?_⟩
    · intro v u
      rw [hchar v u, eqPoly_complete_square, hD0]
      constructor
      · rintro ⟨hu, hsq⟩
        have hv0 : (v - vSN P.b) ^ 2 = 0 := by linarith
        have hv : v = vSN P.b := sub_eq_zero.mp (sq_eq_zero_iff.mp hv0)
        exact ⟨hv, by rw [hu, hv]⟩
      · rintro ⟨hv, hu⟩
        refine ⟨by rw [hu, hv], ?_⟩
        rw [hv]; ring
    · unfold detIzh vSN; ring
    · unfold trIzh vSN; ring
  · intro hlt
    have hDpos : 0 < eqDisc P := by
      rw [eqDisc_eq_iSN_sub]
      linarith
    have hDnn : 0 ≤ eqDisc P := le_of_lt hDpos
    have hspos : 0 < Real.sqrt (eqDisc P) := Real.sqrt_pos.mpr hDpos
    have hfac := eqPoly_factor P hDnn
    have hm : eqPoly P (vMinus P) = 0 := by
      rw [← hfac (vMinus P)]; ring
    have hp : eqPoly P (vPlus P) = 0 := by
      rw [← hfac (vPlus P)]; ring
    refine ⟨(hchar _ _).mpr ⟨rfl, hm⟩, (hchar _ _).mpr ⟨rfl, hp⟩, ?_, ?_, ?_⟩
    · unfold vMinus vSN; linarith
    · unfold vPlus vSN; linarith
    · intro v u
      rw [hchar v u, ← hfac v]
      constructor
      · rintro ⟨hu, hmul⟩
        have h1 : (v - vMinus P) * (v - vPlus P) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hvm | hvp
        · left
          have hv : v = vMinus P := sub_eq_zero.mp hvm
          exact ⟨hv, by rw [hu, hv]⟩
        · right
          have hv : v = vPlus P := sub_eq_zero.mp hvp
          exact ⟨hv, by rw [hu, hv]⟩
      · rintro (⟨hv, hu⟩ | ⟨hv, hu⟩)
        · exact ⟨by rw [hu, hv], by rw [hv]; ring⟩
        · exact ⟨by rw [hu, hv], by rw [hv]; ring⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold iSN; norm_num
    · unfold iSN; norm_num
    · unfold vMinus eqDisc tonicSpikingParams
      have hsq : Real.sqrt ((5 - (1 / 5 : ℝ)) ^ 2 - 4 / 25 * (140 + 3)) = 2 / 5 := by
        rw [show ((5 - (1 / 5 : ℝ)) ^ 2 - 4 / 25 * (140 + 3)) = (2 / 5 : ℝ) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hsq]; norm_num
    · unfold vPlus eqDisc tonicSpikingParams
      have hsq : Real.sqrt ((5 - (1 / 5 : ℝ)) ^ 2 - 4 / 25 * (140 + 3)) = 2 / 5 := by
        rw [show ((5 - (1 / 5 : ℝ)) ^ 2 - 4 / 25 * (140 + 3)) = (2 / 5 : ℝ) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rw [hsq]; norm_num

/-! ### Solution 2: Jacobian Invariants, Saddle Theorem & Complete Stability Classification -/

/-- **Solution 2 (Exact Jacobian, Unconditional Saddle Branch & Eigenvalue Discriminant
    Factorization, Eqs. 16–18, Table 2)**:
    For any admissible `P` (`a > 0, b > 0`) with `I_app < I_SN(b)`:
    1. `tr(jacIzh P v) = trIzh P v` and `det(jacIzh P v) = detIzh P v` identically.
    2. Upper branch `v_+*(P)` has `det(J) = -a √Δ_eq < 0`, hence is unconditionally a **saddle**.
    3. Lower branch `v_-*(P)` has `det(J) = a √Δ_eq > 0` and exact eigenvalue discriminant
       factorization `τ^2 - 4 Δ = (√Δ_eq - (√b + √a)^2)(√Δ_eq - (√b - √a)^2)`.
    4. **Class I excitability (`b ≤ a`)**: `tr(J(v_-*)) < 0` for EVERY `I_app < I_SN(b)`, so no
       Hopf bifurcation can ever occur when `b ≤ a`. -/
theorem solution_jacobian_and_complete_stability_classification (P : IzhParams)
    (hP : Admissible P) (hI : P.Iapp < iSN P.b) :
    (∀ v, Matrix.trace (jacIzh P v) = trIzh P v ∧ Matrix.det (jacIzh P v) = detIzh P v) ∧
    (detIzh P (vPlus P) = -P.a * Real.sqrt (eqDisc P) ∧ detIzh P (vPlus P) < 0) ∧
    (detIzh P (vMinus P) = P.a * Real.sqrt (eqDisc P) ∧ 0 < detIzh P (vMinus P)) ∧
    ((trIzh P (vMinus P)) ^ 2 - 4 * detIzh P (vMinus P) =
      (Real.sqrt (eqDisc P) - (Real.sqrt P.b + Real.sqrt P.a) ^ 2) *
      (Real.sqrt (eqDisc P) - (Real.sqrt P.b - Real.sqrt P.a) ^ 2)) ∧
    (P.b ≤ P.a → trIzh P (vMinus P) < 0) := by
  rcases hP with ⟨ha, hb⟩
  have hDpos : 0 < eqDisc P := by
    rw [eqDisc_eq_iSN_sub]
    linarith
  have hspos : 0 < Real.sqrt (eqDisc P) := Real.sqrt_pos.mpr hDpos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    constructor
    · unfold jacIzh trIzh
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    · unfold jacIzh detIzh
      simp [Matrix.det_fin_two]
      ring
  · refine ⟨detIzh_vPlus P, ?_⟩
    rw [detIzh_vPlus]
    nlinarith
  · refine ⟨detIzh_vMinus P, ?_⟩
    rw [detIzh_vMinus]
    exact mul_pos ha hspos
  · rw [trIzh_vMinus, detIzh_vMinus]
    have hsqa : (Real.sqrt P.a) ^ 2 = P.a := Real.sq_sqrt (le_of_lt ha)
    have hsqb : (Real.sqrt P.b) ^ 2 = P.b := Real.sq_sqrt (le_of_lt hb)
    have hsum : (Real.sqrt P.b + Real.sqrt P.a) ^ 2 + (Real.sqrt P.b - Real.sqrt P.a) ^ 2 =
        2 * (P.b + P.a) := by
      have h1 : (Real.sqrt P.b + Real.sqrt P.a) ^ 2 + (Real.sqrt P.b - Real.sqrt P.a) ^ 2 =
          2 * ((Real.sqrt P.b) ^ 2 + (Real.sqrt P.a) ^ 2) := by ring
      rw [h1, hsqa, hsqb]
    have hprod : (Real.sqrt P.b + Real.sqrt P.a) ^ 2 * (Real.sqrt P.b - Real.sqrt P.a) ^ 2 =
        (P.b - P.a) ^ 2 := by
      have h1 : (Real.sqrt P.b + Real.sqrt P.a) ^ 2 * (Real.sqrt P.b - Real.sqrt P.a) ^ 2 =
          ((Real.sqrt P.b) ^ 2 - (Real.sqrt P.a) ^ 2) ^ 2 := by ring
      rw [h1, hsqa, hsqb]
    set s := Real.sqrt (eqDisc P)
    set r1 := (Real.sqrt P.b + Real.sqrt P.a) ^ 2
    set r2 := (Real.sqrt P.b - Real.sqrt P.a) ^ 2
    calc
      (P.b - P.a - s) ^ 2 - 4 * (P.a * s)
          = s ^ 2 - 2 * (P.b + P.a) * s + (P.b - P.a) ^ 2 := by ring
      _ = s ^ 2 - (r1 + r2) * s + r1 * r2 := by rw [hsum, hprod]
      _ = (s - r1) * (s - r2) := by ring
  · intro hba
    rw [trIzh_vMinus]
    linarith

/-! ### Solution 3: Exact Andronov–Hopf Bifurcation, Spectrum & Analytic Transversality -/

/-- **Solution 3 (Exact Andronov–Hopf Bifurcation & Transversality, Eqs. 19–23)**:
    For any `0 < a < b` (Class II excitability):
    1. `I_H(a, b) < I_SN(b)`, and at `I_app = I_H(a, b)` the lower equilibrium is `v_H(a) = -(25/2)(5-a)`
       with `tr(J) = 0`, `det(J) = a (b - a) > 0`, and exact purely imaginary eigenvalues
       `λ = ± i √(a (b - a))`.
    2. For `I_app < I_H(a, b)`, `tr(J(v_-*)) < 0` (locally stable); for `I_H(a, b) < I_app < I_SN(b)`,
       `tr(J(v_-*)) > 0` (unstable).
    3. Exact analytic transversality: `d/dI [tr(J(v_-*(I)))]|_{I = I_H} = 2 / (25 (b - a)) > 0`
       (hence `d(Re λ)/dI = 1 / (25 (b - a)) > 0`).
    4. Exact Tonic Spiking (`a = 0.02, b = 0.2`) and Tonic Bursting (`a = 0.02, b = 0.25`) values. -/
theorem solution_hopf_bifurcation_and_transversality (P : IzhParams)
    (ha : 0 < P.a) (hab : P.a < P.b) :
    let PH : IzhParams := { P with Iapp := iHopf P.a P.b }
    let ω : ℝ := Real.sqrt (omegaHopfSq P.a P.b)
    (iHopf P.a P.b < iSN P.b) ∧
    (vMinus PH = vHopf P.a ∧ IsEquilibrium PH (vHopf P.a) (P.b * vHopf P.a)) ∧
    (trIzh PH (vHopf P.a) = 0 ∧ detIzh PH (vHopf P.a) = omegaHopfSq P.a P.b ∧
      0 < omegaHopfSq P.a P.b) ∧
    ((Complex.I * (ω : ℂ)) ^ 2 - (trIzh PH (vHopf P.a) : ℂ) * (Complex.I * (ω : ℂ)) +
      (detIzh PH (vHopf P.a) : ℂ) = 0 ∧
     (-(Complex.I * (ω : ℂ))) ^ 2 - (trIzh PH (vHopf P.a) : ℂ) * (-(Complex.I * (ω : ℂ))) +
      (detIzh PH (vHopf P.a) : ℂ) = 0) ∧
    (∀ I, I < iHopf P.a P.b → trIzh { P with Iapp := I } (vMinus { P with Iapp := I }) < 0) ∧
    (∀ I, iHopf P.a P.b < I → I < iSN P.b →
      0 < trIzh { P with Iapp := I } (vMinus { P with Iapp := I })) ∧
    HasDerivAt (fun I => trIzh { P with Iapp := I } (vMinus { P with Iapp := I }))
      (2 / (25 * (P.b - P.a))) (iHopf P.a P.b) ∧
    (iHopf (1 / 50) (1 / 5) = 1519 / 400 ∧ vHopf (1 / 50) = -249 / 4 ∧
      Real.sqrt (omegaHopfSq (1 / 50) (1 / 5)) = 3 / 50 ∧
      iHopf (1 / 50) (1 / 4) = 137 / 200 ∧ omegaHopfSq (1 / 50) (1 / 4) = 23 / 5000) := by
  intro PH ω
  have hba : 0 < P.b - P.a := sub_pos.mpr hab
  have hIH_lt : iHopf P.a P.b < iSN P.b := by
    unfold iHopf
    nlinarith [sq_pos_of_pos hba]
  have hDiscH : eqDisc PH = (P.b - P.a) ^ 2 := by
    rw [eqDisc_eq_iSN_sub]
    dsimp [PH]
    unfold iHopf
    ring
  have hSqrtH : Real.sqrt (eqDisc PH) = P.b - P.a := by
    rw [hDiscH, Real.sqrt_sq (le_of_lt hba)]
  have hvMH : vMinus PH = vHopf P.a := by
    unfold vMinus vHopf
    rw [hSqrtH]
    dsimp [PH]
    ring
  have htrH : trIzh PH (vHopf P.a) = 0 := by
    unfold trIzh vHopf; dsimp [PH]; ring
  have hdetH : detIzh PH (vHopf P.a) = omegaHopfSq P.a P.b := by
    unfold detIzh vHopf omegaHopfSq; dsimp [PH]; ring
  have hωsq_pos : 0 < omegaHopfSq P.a P.b := mul_pos ha hba
  refine ⟨hIH_lt, ⟨hvMH, ?_⟩, ⟨htrH, hdetH, hωsq_pos⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have hsol1 := (solution_equilibria_and_saddle_node PH ha).2.2.2.1 hIH_lt
    have heq := hsol1.1
    rw [hvMH] at heq
    exact heq
  · have hω2 : ((ω : ℂ)) ^ 2 = (omegaHopfSq P.a P.b : ℂ) := by
      norm_cast
      exact Real.sq_sqrt (le_of_lt hωsq_pos)
    rw [htrH, hdetH]
    constructor
    · calc
        (Complex.I * (ω : ℂ)) ^ 2 - ((0 : ℝ) : ℂ) * (Complex.I * (ω : ℂ)) + (omegaHopfSq P.a P.b : ℂ)
            = Complex.I ^ 2 * (ω : ℂ) ^ 2 + (omegaHopfSq P.a P.b : ℂ) := by push_cast; ring
        _ = (-1) * (omegaHopfSq P.a P.b : ℂ) + (omegaHopfSq P.a P.b : ℂ) := by
            rw [Complex.I_sq, hω2]
        _ = 0 := by ring
    · calc
        (-(Complex.I * (ω : ℂ))) ^ 2 - ((0 : ℝ) : ℂ) * (-(Complex.I * (ω : ℂ))) +
            (omegaHopfSq P.a P.b : ℂ)
            = Complex.I ^ 2 * (ω : ℂ) ^ 2 + (omegaHopfSq P.a P.b : ℂ) := by push_cast; ring
        _ = (-1) * (omegaHopfSq P.a P.b : ℂ) + (omegaHopfSq P.a P.b : ℂ) := by
            rw [Complex.I_sq, hω2]
        _ = 0 := by ring
  · intro I hIlt
    rw [trIzh_vMinus]
    dsimp
    have hDgt : (P.b - P.a) ^ 2 < eqDisc { P with Iapp := I } := by
      rw [eqDisc_eq_iSN_sub]
      dsimp
      unfold iHopf at hIlt
      linarith
    have hsq_lt : P.b - P.a < Real.sqrt (eqDisc { P with Iapp := I }) := by
      rw [← Real.sqrt_sq (le_of_lt hba)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hDgt
    linarith
  · intro I hIgt hIlt
    rw [trIzh_vMinus]
    dsimp
    have hDpos : 0 < eqDisc { P with Iapp := I } := by
      rw [eqDisc_eq_iSN_sub]
      dsimp
      linarith
    have hDlt : eqDisc { P with Iapp := I } < (P.b - P.a) ^ 2 := by
      rw [eqDisc_eq_iSN_sub]
      dsimp
      unfold iHopf at hIgt
      linarith
    have hsq_lt : Real.sqrt (eqDisc { P with Iapp := I }) < P.b - P.a := by
      rw [← Real.sqrt_sq (le_of_lt hba)]
      exact Real.sqrt_lt_sqrt (le_of_lt hDpos) hDlt
    linarith
  · have hfn : (fun I => trIzh { P with Iapp := I } (vMinus { P with Iapp := I })) =
        fun I => (P.b - P.a) - Real.sqrt ((4 / 25 : ℝ) * (iSN P.b - I)) := by
      funext I
      rw [trIzh_vMinus, eqDisc_eq_iSN_sub]
    rw [hfn]
    have hg : HasDerivAt (fun I : ℝ => (4 / 25 : ℝ) * (iSN P.b - I)) (-(4 / 25 : ℝ))
        (iHopf P.a P.b) := by
      have h1 : HasDerivAt (fun I : ℝ => iSN P.b - I) (-1) (iHopf P.a P.b) := by
        simpa using (hasDerivAt_id (iHopf P.a P.b)).const_sub (iSN P.b)
      simpa using h1.const_mul (4 / 25 : ℝ)
    have hval : (4 / 25 : ℝ) * (iSN P.b - iHopf P.a P.b) = (P.b - P.a) ^ 2 := by
      unfold iHopf; ring
    have hne : (4 / 25 : ℝ) * (iSN P.b - iHopf P.a P.b) ≠ 0 := by
      rw [hval]
      exact pow_ne_zero 2 (ne_of_gt hba)
    have hsqrt_d : HasDerivAt (fun I : ℝ => Real.sqrt ((4 / 25 : ℝ) * (iSN P.b - I)))
        ((-(4 / 25 : ℝ)) / (2 * Real.sqrt ((4 / 25 : ℝ) * (iSN P.b - iHopf P.a P.b))))
        (iHopf P.a P.b) := hg.sqrt hne
    have hsub := (hasDerivAt_const (iHopf P.a P.b) (P.b - P.a)).sub hsqrt_d
    have hderiv_eq :
        0 - (-(4 / 25 : ℝ)) / (2 * Real.sqrt ((4 / 25 : ℝ) * (iSN P.b - iHopf P.a P.b))) =
        2 / (25 * (P.b - P.a)) := by
      rw [hval, Real.sqrt_sq (le_of_lt hba)]
      have hbane : P.b - P.a ≠ 0 := ne_of_gt hba
      field_simp [hbane]
      ring
    rwa [hderiv_eq] at hsub
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold iHopf iSN; norm_num
    · unfold vHopf; norm_num
    · unfold omegaHopfSq
      rw [show (1 / 50 : ℝ) * (1 / 5 - 1 / 50) = (3 / 50 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    · unfold iHopf iSN; norm_num
    · unfold omegaHopfSq; norm_num

/-! ### Solution 4: Exact Quartic Poincaré–Lyapunov Form & Universal Subcriticality -/

/-- **Solution 4 (Universal Subcriticality of the Izhikevich Hopf Bifurcation)**:
    At the Hopf equilibrium `(v_H(a), b v_H(a))` for ANY `0 < a < b`, transforming to Jordan
    coordinates `x = u_1`, `y = a u_1 + ω u_2` with `ω = √(a (b - a))`:
    1. The exact shifted Izhikevich ODE coincides identically with `(hopfJordanF1, hopfJordanF2)`.
    2. `poincareLyapIzhDu1` and `poincareLyapIzhDu2` are the exact partial derivatives of
       `poincareLyapIzh`.
    3. The Lie derivative along the Hopf normal-form vector field satisfies the exact algebraic
       identity `∂_1 V * f_1 + ∂_2 V * f_2 = firstLyapCoeff a b * (u_1^2 + u_2^2)^2 + R_5(u_1, u_2)`
       where `R_5` is homogeneous of degree 5 (`R_5(t u_1, t u_2) = t^5 R_5(u_1, u_2)`).
    4. `firstLyapCoeff a b = 1 / (2500 (b - a)) > 0` ALWAYS — proving that the Izhikevich
       Andronov–Hopf bifurcation is **universally subcritical** (an unstable limit cycle exists
       for `I_app < I_H`, rather than a supercritical limit cycle smoothly emerging for `I_app ≥ I_H`). -/
theorem solution_subcritical_hopf_lyapunov_coefficient (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    let ω : ℝ := Real.sqrt (omegaHopfSq a b)
    let PH : IzhParams := ⟨a, b, 0, 0, iHopf a b⟩
    (∀ u1 u2,
      rhsV PH (vHopf a + u1) (b * vHopf a + (a * u1 + ω * u2)) = hopfJordanF1 ω u1 u2 ∧
      (rhsU PH (vHopf a + u1) (b * vHopf a + (a * u1 + ω * u2)) -
        a * rhsV PH (vHopf a + u1) (b * vHopf a + (a * u1 + ω * u2))) / ω =
        hopfJordanF2 a ω u1 u2) ∧
    (∀ u1 u2,
      HasDerivAt (fun x => poincareLyapIzh a ω x u2) (poincareLyapIzhDu1 a ω u1 u2) u1 ∧
      HasDerivAt (fun y => poincareLyapIzh a ω u1 y) (poincareLyapIzhDu2 a ω u1 u2) u2) ∧
    (∃ R5 : ℝ → ℝ → ℝ,
      (∀ t u1 u2, R5 (t * u1) (t * u2) = t ^ 5 * R5 u1 u2) ∧
      (∀ u1 u2,
        poincareLyapIzhDu1 a ω u1 u2 * hopfJordanF1 ω u1 u2 +
        poincareLyapIzhDu2 a ω u1 u2 * hopfJordanF2 a ω u1 u2 =
        firstLyapCoeff a b * (u1 ^ 2 + u2 ^ 2) ^ 2 + R5 u1 u2)) ∧
    0 < firstLyapCoeff a b := by
  intro ω PH
  have hba : 0 < b - a := sub_pos.mpr hab
  have hωsq : ω ^ 2 = a * (b - a) := Real.sq_sqrt (le_of_lt (mul_pos ha hba))
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (mul_pos ha hba)
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  have hbane : b - a ≠ 0 := ne_of_gt hba
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u1 u2
    constructor
    · dsimp only [PH]
      unfold rhsV vHopf iHopf iSN hopfJordanF1
      ring
    · dsimp only [PH]
      unfold rhsU rhsV vHopf iHopf iSN hopfJordanF2
      have hnum :
          a * (b * (-(25 / 2 : ℝ) * (5 - a) + u1) - (b * (-(25 / 2 : ℝ) * (5 - a)) + (a * u1 + ω * u2))) -
          a * ((1 / 25 : ℝ) * (-(25 / 2 : ℝ) * (5 - a) + u1) ^ 2 + 5 * (-(25 / 2 : ℝ) * (5 - a) + u1) + 140 -
              (b * (-(25 / 2 : ℝ) * (5 - a)) + (a * u1 + ω * u2)) +
              ((25 / 4 : ℝ) * (5 - b) ^ 2 - 140 - (25 / 4 : ℝ) * (b - a) ^ 2))
          = a * (b - a) * u1 - a * ((1 / 25 : ℝ) * u1 ^ 2) := by ring
      rw [hnum, ← hωsq]
      field_simp [hωne]
  · intro u1 u2
    constructor
    · unfold poincareLyapIzh poincareLyapIzhDu1
      dsimp only
      have hd : HasDerivAt
          (fun x : ℝ =>
            (x ^ 2 + u2 ^ 2) / 2
              + (-(a * (1 / 25 : ℝ) / (3 * ω ^ 2)) * x ^ 3
                 - (1 / 25 : ℝ) / ω * x ^ 2 * u2
                 - 2 * (1 / 25 : ℝ) / (3 * ω) * u2 ^ 3)
              + (a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * x ^ 3 * u2
                 + (1 / 25 : ℝ) ^ 2 / ω ^ 2 * x ^ 2 * u2 ^ 2
                 - a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * x * u2 ^ 3
                 + (1 / 25 : ℝ) ^ 2 / (2 * ω ^ 2) * u2 ^ 4))
          (((2 * u1 ^ (2 - 1) + 0) / 2)
              + (-(a * (1 / 25 : ℝ) / (3 * ω ^ 2)) * (3 * u1 ^ (3 - 1))
                 - (1 / 25 : ℝ) / ω * (2 * u1 ^ (2 - 1)) * u2
                 - 0)
              + (a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * (3 * u1 ^ (3 - 1)) * u2
                 + (1 / 25 : ℝ) ^ 2 / ω ^ 2 * (2 * u1 ^ (2 - 1)) * u2 ^ 2
                 - a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * 1 * u2 ^ 3
                 + 0)) u1 := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u1 ^ (2 - 1)) u1 := by
          simpa using hasDerivAt_pow 2 u1
        have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u1 ^ (3 - 1)) u1 := by
          simpa using hasDerivAt_pow 3 u1
        have hi : HasDerivAt (fun x : ℝ => x) 1 u1 := hasDerivAt_id u1
        exact ((((h1.add (hasDerivAt_const u1 _)).div_const 2).add
          (((h2.const_mul _).sub ((h1.const_mul _).mul_const u2)).sub
            (hasDerivAt_const u1 _))).add
          (((((h2.const_mul _).mul_const u2).add
            ((h1.const_mul _).mul_const (u2 ^ 2))).sub
            ((hi.const_mul _).mul_const (u2 ^ 3))).add
            (hasDerivAt_const u1 _)))
      convert hd using 1
      ring
    · unfold poincareLyapIzh poincareLyapIzhDu2
      dsimp only
      have hd : HasDerivAt
          (fun y : ℝ =>
            (u1 ^ 2 + y ^ 2) / 2
              + (-(a * (1 / 25 : ℝ) / (3 * ω ^ 2)) * u1 ^ 3
                 - (1 / 25 : ℝ) / ω * u1 ^ 2 * y
                 - 2 * (1 / 25 : ℝ) / (3 * ω) * y ^ 3)
              + (a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * u1 ^ 3 * y
                 + (1 / 25 : ℝ) ^ 2 / ω ^ 2 * u1 ^ 2 * y ^ 2
                 - a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * u1 * y ^ 3
                 + (1 / 25 : ℝ) ^ 2 / (2 * ω ^ 2) * y ^ 4))
          (((0 + 2 * u2 ^ (2 - 1)) / 2)
              + (0
                 - (1 / 25 : ℝ) / ω * u1 ^ 2 * 1
                 - 2 * (1 / 25 : ℝ) / (3 * ω) * (3 * u2 ^ (3 - 1)))
              + (a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * u1 ^ 3 * 1
                 + (1 / 25 : ℝ) ^ 2 / ω ^ 2 * u1 ^ 2 * (2 * u2 ^ (2 - 1))
                 - a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 3) * u1 * (3 * u2 ^ (3 - 1))
                 + (1 / 25 : ℝ) ^ 2 / (2 * ω ^ 2) * (4 * u2 ^ (4 - 1)))) u2 := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u2 ^ (2 - 1)) u2 := by
          simpa using hasDerivAt_pow 2 u2
        have h2 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * u2 ^ (3 - 1)) u2 := by
          simpa using hasDerivAt_pow 3 u2
        have h3 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * u2 ^ (4 - 1)) u2 := by
          simpa using hasDerivAt_pow 4 u2
        have hi : HasDerivAt (fun y : ℝ => y) 1 u2 := hasDerivAt_id u2
        exact (((((hasDerivAt_const u2 _).add h1).div_const 2).add
          (((hasDerivAt_const u2 _).sub (hi.const_mul _)).sub (h2.const_mul _))).add
          ((((hi.const_mul _).add (h1.const_mul _)).sub (h2.const_mul _)).add (h3.const_mul _)))
      convert hd using 1
      ring
  · let c2 : ℝ := 1 / 25
    let R5 : ℝ → ℝ → ℝ := fun u1 u2 =>
      ((3 * a * c2 ^ 2 / (4 * ω ^ 3)) * u1 ^ 2 * u2
        + (2 * c2 ^ 2 / ω ^ 2) * u1 * u2 ^ 2
        - (a * c2 ^ 2 / (4 * ω ^ 3)) * u2 ^ 3) * (c2 * u1 ^ 2)
      + ((a * c2 ^ 2 / (4 * ω ^ 3)) * u1 ^ 3
        + (2 * c2 ^ 2 / ω ^ 2) * u1 ^ 2 * u2
        - (3 * a * c2 ^ 2 / (4 * ω ^ 3)) * u1 * u2 ^ 2
        + (2 * c2 ^ 2 / ω ^ 2) * u2 ^ 3) * (-(a / ω) * (c2 * u1 ^ 2))
    refine ⟨R5, ?_, ?_⟩
    · intro t u1 u2
      dsimp only [R5]
      ring
    · intro u1 u2
      unfold poincareLyapIzhDu1 poincareLyapIzhDu2 hopfJordanF1 hopfJordanF2 firstLyapCoeff
      dsimp only [R5, c2]
      have hcoeff : a * (1 / 25 : ℝ) ^ 2 / (4 * ω ^ 2) = 1 / (2500 * (b - a)) := by
        rw [hωsq]
        have hane : a ≠ 0 := ne_of_gt ha
        field_simp [hane, hbane]
        ring
      rw [← hcoeff]
      field_simp [hωne]
      ring
  · unfold firstLyapCoeff
    positivity

/-! ### Solution 5: Linear-Mode CORDIC Algorithm Invariant & Exact Error Bound -/

/-- **Solution 5 (Linear-Mode CORDIC Multiplier Invariant & 13-Iteration Error Bound,
    Eqs. 3–5, Fig. 1)**:
    1. Exact algebraic loop invariant: `cordicMul m steps x y + x * w_final = x * y`.
    2. Exact convergence bound: whenever `|y| ≤ 2^(1 - m)`, the residual satisfies
       `|w_final| ≤ 2^(1 - m - steps)`, hence `|cordicMul m steps x y - x * y| ≤ |x| * 2^(1 - m - steps)`.
    3. Paper instantiation (`m = -6, steps = 13`, i.e., `j ∈ [-6, +6]`): covers `|v| ≤ 128`
       (hence the entire physiological membrane potential interval `[-70, 30]`), with exact
       quadratic approximation bound `|cordicIzhQuad v - 0.04 v^2| ≤ |v| / 1600`
       (at most `7 / 160 = 0.04375 mV/ms` on `[-70, 30]`). -/
theorem solution_cordic_invariant_and_error_bound :
    (∀ (m : ℤ) (steps : ℕ) (x y : ℝ),
      cordicMul m steps x y + x * (cordicLoop m steps x (y, 0)).1 = x * y) ∧
    (∀ (m : ℤ) (steps : ℕ) (x y : ℝ),
      |y| ≤ (2 : ℝ) ^ (1 - m) →
      |cordicMul m steps x y - x * y| ≤ |x| * (2 : ℝ) ^ (1 - m - (steps : ℤ))) ∧
    (∀ v : ℝ, |v| ≤ 128 →
      |cordicIzhQuad v - (1 / 25 : ℝ) * v ^ 2| ≤ |v| / 1600) ∧
    (∀ v : ℝ, -70 ≤ v → v ≤ 30 →
      |cordicIzhQuad v - (1 / 25 : ℝ) * v ^ 2| ≤ 7 / 160) := by
  have hinv : ∀ (m : ℤ) (steps : ℕ) (x y : ℝ),
      cordicMul m steps x y + x * (cordicLoop m steps x (y, 0)).1 = x * y := by
    intro m steps x y
    unfold cordicMul
    simpa using cordicLoop_invariant m steps x (y, 0)
  have herr : ∀ (m : ℤ) (steps : ℕ) (x y : ℝ),
      |y| ≤ (2 : ℝ) ^ (1 - m) →
      |cordicMul m steps x y - x * y| ≤ |x| * (2 : ℝ) ^ (1 - m - (steps : ℤ)) := by
    intro m steps x y hy
    have hdiff : cordicMul m steps x y - x * y = -x * (cordicLoop m steps x (y, 0)).1 := by
      linarith [hinv m steps x y]
    rw [hdiff, abs_mul, abs_neg]
    have hres := cordicLoop_residual_bound m steps x (y, 0) (by simpa using hy)
    exact mul_le_mul_of_nonneg_left hres (abs_nonneg x)
  have hquad : ∀ v : ℝ, |v| ≤ 128 →
      |cordicIzhQuad v - (1 / 25 : ℝ) * v ^ 2| ≤ |v| / 1600 := by
    intro v hv
    unfold cordicIzhQuad
    have h1 : (1 / 25 : ℝ) * cordicMul (-6) 13 v v - (1 / 25 : ℝ) * v ^ 2 =
        (1 / 25 : ℝ) * (cordicMul (-6) 13 v v - v * v) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 25)]
    have hpow1 : (2 : ℝ) ^ (1 - (-6 : ℤ)) = 128 := by norm_num
    have hpow2 : (2 : ℝ) ^ (1 - (-6 : ℤ) - ((13 : ℕ) : ℤ)) = 1 / 64 := by norm_num
    have hm := herr (-6) 13 v v (by rw [hpow1]; exact hv)
    rw [hpow2] at hm
    linarith
  refine ⟨hinv, herr, hquad, ?_⟩
  intro v hlo hhi
  have hv70 : |v| ≤ 70 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 := hquad v (by linarith)
  linarith

/-! ### Solution 6: CORDIC Perturbation Bounds on Equilibria, Saddle-Node & Hopf Point -/

/-- **Solution 6 (Equilibrium, Saddle-Node & Hopf Perturbation Bounds under CORDIC Approximation)**:
    For any perturbed Izhikevich voltage vector field `rhsVCordic P delta` with `P.a > 0`:
    1. If `(v_c, u_c)` is a CORDIC equilibrium with `|delta v_c| ≤ ε`, then `I_app ≤ I_SN(b) + ε`
       (no equilibrium persists beyond `I_SN(b) + ε`).
    2. If `I_app < I_SN(b)` and `v_c ≤ v_SN(b)` (lower resting branch), then the equilibrium
       voltage shift obeys `|v_c - v_-*(P)| ≤ 2 ε / √Δ_eq` and `|u_c - b v_-*(P)| ≤ 2 |b| ε / √Δ_eq`.
    3. If `|delta'(v_H^c)| ≤ η` at a CORDIC Hopf equilibrium (`0.08 v_H^c + delta'(v_H^c) + 5 - a = 0`),
       then the Hopf voltage shift obeys `|v_H^c - v_H(a)| ≤ (25 / 2) η`. -/
theorem solution_cordic_equilibrium_and_bifurcation_perturbation
    (P : IzhParams) (ha : 0 < P.a) (delta : ℝ → ℝ) (ε η : ℝ) :
    (∀ v_c u_c, rhsVCordic P delta v_c u_c = 0 → rhsU P v_c u_c = 0 →
      |delta v_c| ≤ ε →
      P.Iapp ≤ iSN P.b + ε ∧
      (P.Iapp < iSN P.b → v_c ≤ vSN P.b →
        |v_c - vMinus P| ≤ 2 * ε / Real.sqrt (eqDisc P) ∧
        |u_c - P.b * vMinus P| ≤ 2 * |P.b| * ε / Real.sqrt (eqDisc P))) ∧
    (∀ vHc dprime, (2 / 25 : ℝ) * vHc + dprime + 5 - P.a = 0 → |dprime| ≤ η →
      |vHc - vHopf P.a| ≤ (25 / 2 : ℝ) * η) := by
  constructor
  · intro v_c u_c hv hu hdel
    have hu0 : P.b * v_c - u_c = 0 := (mul_eq_zero.mp hu).resolve_left (ne_of_gt ha)
    have hueq : u_c = P.b * v_c := by linarith
    have hpoly : eqPoly P v_c = -delta v_c := by
      unfold rhsVCordic rhsV at hv
      unfold eqPoly
      rw [hueq] at hv
      linarith
    have habsp : |eqPoly P v_c| ≤ ε := by
      rw [hpoly, abs_neg]
      exact hdel
    constructor
    · have hsq := eqPoly_complete_square P v_c
      have hdisc := eqDisc_eq_iSN_sub P
      have h1 : eqPoly P v_c ≤ ε := (abs_le.mp habsp).2
      have hnn : 0 ≤ (v_c - vSN P.b) ^ 2 := sq_nonneg _
      nlinarith
    · intro hI hle
      have hDpos : 0 < eqDisc P := by
        rw [eqDisc_eq_iSN_sub]; linarith
      have hspos : 0 < Real.sqrt (eqDisc P) := Real.sqrt_pos.mpr hDpos
      have hfac := eqPoly_factor P (le_of_lt hDpos) v_c
      have hprod : |v_c - vMinus P| * |v_c - vPlus P| ≤ 25 * ε := by
        have h2 : (1 / 25 : ℝ) * (|v_c - vMinus P| * |v_c - vPlus P|) = |eqPoly P v_c| := by
          rw [← hfac, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 25), mul_assoc]
        linarith
      have hgap : (25 / 2 : ℝ) * Real.sqrt (eqDisc P) ≤ |v_c - vPlus P| := by
        have hvp : vPlus P - vSN P.b = (25 / 2 : ℝ) * Real.sqrt (eqDisc P) := by
          unfold vPlus vSN; ring
        have hneg : v_c - vPlus P ≤ -((25 / 2 : ℝ) * Real.sqrt (eqDisc P)) := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hv_bound : |v_c - vMinus P| ≤ 2 * ε / Real.sqrt (eqDisc P) := by
        rw [le_div_iff₀ hspos]
        have hmul : |v_c - vMinus P| * ((25 / 2 : ℝ) * Real.sqrt (eqDisc P)) ≤ 25 * ε := by
          calc
            |v_c - vMinus P| * ((25 / 2 : ℝ) * Real.sqrt (eqDisc P))
                ≤ |v_c - vMinus P| * |v_c - vPlus P| :=
              mul_le_mul_of_nonneg_left hgap (abs_nonneg _)
            _ ≤ 25 * ε := hprod
        linarith
      refine ⟨hv_bound, ?_⟩
      have hudiff : u_c - P.b * vMinus P = P.b * (v_c - vMinus P) := by
        rw [hueq]; ring
      rw [hudiff, abs_mul]
      calc
        |P.b| * |v_c - vMinus P| ≤ |P.b| * (2 * ε / Real.sqrt (eqDisc P)) :=
          mul_le_mul_of_nonneg_left hv_bound (abs_nonneg _)
        _ = 2 * |P.b| * ε / Real.sqrt (eqDisc P) := by ring
  · intro vHc dprime htr hdp
    have hdiff : vHc - vHopf P.a = -(25 / 2 : ℝ) * dprime := by
      unfold vHopf
      linarith
    rw [hdiff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 25 / 2)]
    nlinarith

/-! ### Solution 7: Forward Euler Discretization, Jury Stability & Neimark–Sacker Shift -/

/-- **Solution 7 (Forward Euler Discretization, Schur–Cohn/Jury Criteria & Exact Neimark–Sacker
    Bifurcation Shift, Eqs. 28–29, `dt = 1/32`)**:
    1. Exact Forward Euler Jacobian `J_d = I + h J` has `tr(J_d) = 2 + h τ`, `det(J_d) = 1 + h τ + h^2 Δ`,
       matching `juryFold`, `juryFlip`, and `juryNS`.
    2. At the continuous Hopf point `I = I_H(a, b)`, `det(J_d) = 1 + h^2 a (b - a) > 1` for EVERY
       step size `h > 0` — Forward Euler ALWAYS destabilizes the resting state strictly before `I_H`.
    3. Exact discrete Neimark–Sacker current `I_NS(a, b, h) = I_SN(b) - (25/4)((b - a)/(1 - h a))^2`:
       for `0 < a < b` and `0 < h a < 1`, `juryNS = 0` at `I_NS`, with exact positive shift
       `I_H(a, b) - I_NS(a, b, h) = (25/4)(b - a)^2 (h a (2 - h a)) / (1 - h a)^2 > 0`.
    4. Paper FPGA certification (`dt = 1/32`, `a = 0.02, b = 0.2`): `I_NS = 1078756 / 284089 < 1519 / 400`,
       and all three Jury stability inequalities hold strictly at Table 2's `I = 3` (`v* = -65`). -/
theorem solution_euler_discretization_jury_and_neimark_sacker (P : IzhParams)
    (ha : 0 < P.a) (hab : P.a < P.b) (h : ℝ) (hh : 0 < h) (hha : h * P.a < 1) :
    (∀ v,
      Matrix.trace (eulerJac P h v) = 2 + h * trIzh P v ∧
      Matrix.det (eulerJac P h v) = 1 + h * trIzh P v + h ^ 2 * detIzh P v ∧
      1 - Matrix.trace (eulerJac P h v) + Matrix.det (eulerJac P h v) = juryFold P h v ∧
      1 + Matrix.trace (eulerJac P h v) + Matrix.det (eulerJac P h v) = juryFlip P h v ∧
      1 - Matrix.det (eulerJac P h v) = juryNS P h v) ∧
    (Matrix.det (eulerJac P h (vHopf P.a)) = 1 + h ^ 2 * omegaHopfSq P.a P.b ∧
      1 < Matrix.det (eulerJac P h (vHopf P.a))) ∧
    (let PNS : IzhParams := { P with Iapp := iEulerNS P.a P.b h };
      iEulerNS P.a P.b h < iHopf P.a P.b ∧
      iHopf P.a P.b - iEulerNS P.a P.b h =
        (25 / 4 : ℝ) * (P.b - P.a) ^ 2 * (h * P.a * (2 - h * P.a)) / (1 - h * P.a) ^ 2 ∧
      juryNS PNS h (vMinus PNS) = 0 ∧
      0 < juryFold PNS h (vMinus PNS)) ∧
    (iEulerNS (1 / 50) (1 / 5) dtPaper = 1078756 / 284089 ∧
      iEulerNS (1 / 50) (1 / 5) dtPaper < iHopf (1 / 50) (1 / 5) ∧
      0 < juryFold (tonicSpikingParams 3) dtPaper (-65) ∧
      0 < juryFlip (tonicSpikingParams 3) dtPaper (-65) ∧
      0 < juryNS (tonicSpikingParams 3) dtPaper (-65)) := by
  have hba : 0 < P.b - P.a := sub_pos.mpr hab
  have h1ha : 0 < 1 - h * P.a := sub_pos.mpr hha
  have hjac : ∀ v,
      Matrix.trace (eulerJac P h v) = 2 + h * trIzh P v ∧
      Matrix.det (eulerJac P h v) = 1 + h * trIzh P v + h ^ 2 * detIzh P v ∧
      1 - Matrix.trace (eulerJac P h v) + Matrix.det (eulerJac P h v) = juryFold P h v ∧
      1 + Matrix.trace (eulerJac P h v) + Matrix.det (eulerJac P h v) = juryFlip P h v ∧
      1 - Matrix.det (eulerJac P h v) = juryNS P h v := by
    intro v
    have htr : Matrix.trace (eulerJac P h v) = 2 + h * trIzh P v := by
      unfold eulerJac trIzh
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    have hdet : Matrix.det (eulerJac P h v) = 1 + h * trIzh P v + h ^ 2 * detIzh P v := by
      unfold eulerJac trIzh detIzh
      simp [Matrix.det_fin_two]
      ring
    refine ⟨htr, hdet, ?_, ?_, ?_⟩
    · rw [htr, hdet]; unfold juryFold; ring
    · rw [htr, hdet]; unfold juryFlip; ring
    · rw [hdet]; unfold juryNS; ring
  refine ⟨hjac, ?_, ?_, ?_⟩
  · have htrH : trIzh P (vHopf P.a) = 0 := by unfold trIzh vHopf; ring
    have hdetH : detIzh P (vHopf P.a) = omegaHopfSq P.a P.b := by
      unfold detIzh vHopf omegaHopfSq; ring
    have hd := (hjac (vHopf P.a)).2.1
    rw [htrH, hdetH] at hd
    have hωpos : 0 < omegaHopfSq P.a P.b := mul_pos ha hba
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_pos_of_pos hh]
  · intro PNS
    have hshift :
        iHopf P.a P.b - iEulerNS P.a P.b h =
        (25 / 4 : ℝ) * (P.b - P.a) ^ 2 * (h * P.a * (2 - h * P.a)) / (1 - h * P.a) ^ 2 := by
      unfold iHopf iEulerNS
      have hne2 : (1 - h * P.a) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h1ha)
      rw [div_pow, eq_div_iff hne2]
      have hcancel : (P.b - P.a) ^ 2 / (1 - h * P.a) ^ 2 * (1 - h * P.a) ^ 2 = (P.b - P.a) ^ 2 :=
        div_mul_cancel₀ _ hne2
      calc
        (iSN P.b - 25 / 4 * (P.b - P.a) ^ 2 - (iSN P.b - 25 / 4 * ((P.b - P.a) ^ 2 / (1 - h * P.a) ^ 2))) *
            (1 - h * P.a) ^ 2
            = 25 / 4 * ((P.b - P.a) ^ 2 / (1 - h * P.a) ^ 2 * (1 - h * P.a) ^ 2) -
              25 / 4 * (P.b - P.a) ^ 2 * (1 - h * P.a) ^ 2 := by ring
        _ = 25 / 4 * (P.b - P.a) ^ 2 - 25 / 4 * (P.b - P.a) ^ 2 * (1 - h * P.a) ^ 2 := by
            rw [hcancel]
        _ = 25 / 4 * (P.b - P.a) ^ 2 * (h * P.a * (2 - h * P.a)) := by ring
    have hshift_pos : 0 < iHopf P.a P.b - iEulerNS P.a P.b h := by
      rw [hshift]
      have h2ha : 0 < 2 - h * P.a := by linarith
      have hnum : 0 < (25 / 4 : ℝ) * (P.b - P.a) ^ 2 * (h * P.a * (2 - h * P.a)) := by
        positivity
      exact div_pos hnum (sq_pos_of_pos h1ha)
    have hDiscNS : eqDisc PNS = ((P.b - P.a) / (1 - h * P.a)) ^ 2 := by
      rw [eqDisc_eq_iSN_sub]
      dsimp [PNS]
      unfold iEulerNS
      ring
    have hSqrtNS : Real.sqrt (eqDisc PNS) = (P.b - P.a) / (1 - h * P.a) := by
      rw [hDiscNS, Real.sqrt_sq (le_of_lt (div_pos hba h1ha))]
    refine ⟨by linarith, hshift, ?_, ?_⟩
    · unfold juryNS
      rw [trIzh_vMinus, detIzh_vMinus, hSqrtNS]
      dsimp [PNS]
      have hne : 1 - h * P.a ≠ 0 := ne_of_gt h1ha
      field_simp [hne]
      ring
    · unfold juryFold
      rw [detIzh_vMinus, hSqrtNS]
      dsimp [PNS]
      have hspos : 0 < (P.b - P.a) / (1 - h * P.a) := div_pos hba h1ha
      positivity
  · unfold iEulerNS iHopf iSN dtPaper juryFold juryFlip juryNS
      trIzh detIzh tonicSpikingParams
    norm_num

/-! ### Solution 8: Machine-Verified Audit of Published Paper Errata (Andabili et al. 2025) -/

/-- **Solution 8 (Published Paper Errata Audit — Andabili, Nazari & Moosazadeh 2025, *Sci Rep*)**:
    Certifies five concrete mathematical & arithmetic errors in the published text and tables:
    1. **Eq. (21) dual sign error**: the printed `v_2*` formula yields `> -47` at `I = 3` (exact
       residual `eqPoly = 6 ≠ 0`) instead of the true lower root `-65`.
    2. **Eq. (22) trace typo (`4.8` vs `4.98`)**: `paperEq22Printed (-62.25) = -0.18 ≠ 0`; its sole
       root is `v = -60 = v_SN`, where `detIzh = 0` (contradicting Eq. 19's `Δ > 0`), whereas the
       true trace vanishes at `v_H = -62.25` with `detIzh = 0.0036`.
    3. **Hopf eigenvalues arithmetic error (`±0.0663i` vs `±0.06i`)**: true `detIzh = (3/50)^2 = 0.0036`
       gives exact `±0.06i`, while flipping `AD = -a^2` to `+a^2` gives `a(b + a) = 0.0044`, whose
       square root lies in `(0.0663, 0.0664)`.
    4. **Table 2 sign & digit errata**: at `I = 1`, both eigenvalues of the lower equilibrium are
       strictly negative (refuting Table 2's printed `+0.0286`); at `I = 2`, the lower equilibrium
       has `detIzh > 0` (refuting Table 2's `-0.0113`), and the upper equilibrium `-60 + 5√2` lies
       in `(-52.93, -52.92)` (refuting Table 2's `-52.9889` while matching `u_1* ≈ -10.5858`).
    5. **Table 3 Ref. [31] `CF3` 100-fold error**: `(6.6×10^-1 / 112.6 MHz) × 4.6 mW > 2.69×10^-11`,
       exceeding the published `2.7×10^-13` by a factor of `~100`. -/
theorem solution_published_paper_errata_audit :
    -- (1) Eq. (21) dual sign error: exact residual eqPoly = 2 * I (= 6 at I = 3)
    (paperEq21Printed 3 > -47 ∧ eqPoly (tonicSpikingParams 3) (paperEq21Printed 3) = 6) ∧
    -- (2) Eq. (22) trace typo (4.8 vs 4.98)
    (paperEq22Printed (-249 / 4) = -9 / 50 ∧
      (∀ v, paperEq22Printed v = 0 ↔ v = vSN (1 / 5)) ∧
      detIzh (tonicSpikingParams 4) (vSN (1 / 5)) = 0 ∧
      trIzh (tonicSpikingParams (1519 / 400)) (-249 / 4) = 0) ∧
    -- (3) Hopf eigenvalue ±0.0663i vs ±0.06i
    (detIzh (tonicSpikingParams (1519 / 400)) (-249 / 4) = (3 / 50 : ℝ) ^ 2 ∧
      (663 / 10000 : ℝ) ^ 2 < (1 / 50 : ℝ) * (1 / 5 + 1 / 50) ∧
      (1 / 50 : ℝ) * (1 / 5 + 1 / 50) < (664 / 10000 : ℝ) ^ 2) ∧
    -- (4) Table 2 I=1 (both eigenvalues negative) & I=2 (det > 0 and v_1* ∈ (-52.93, -52.92))
    (let P1 := tonicSpikingParams 1;
     let P2 := tonicSpikingParams 2;
      (∀ lam, charPolyIzh P1 (vMinus P1) lam = 0 → lam < 0) ∧
      0 < detIzh P2 (vMinus P2) ∧
      -5293 / 100 < vPlus P2 ∧ vPlus P2 < -5292 / 100) ∧
    -- (5) Table 3 Ref [31] CF3 100-fold discrepancy (2.696e-11 vs 2.7e-13)
    ((66 / 100 : ℝ) / ((1126 / 10 : ℝ) * 10 ^ 6) * ((46 / 10 : ℝ) * (1 / 1000 : ℝ)) >
      99 * ((27 / 10 : ℝ) * (1 / 10 ^ 13 : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hs1 : (105 / 100 : ℝ) < Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 105 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgt : paperEq21Printed 3 > -47 := by
      unfold paperEq21Printed
      linarith
    refine ⟨hgt, ?_⟩
    unfold eqPoly paperEq21Printed tonicSpikingParams
    have hsq : (Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * 3)) ^ 2 = 28 / 25 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hrew :
        (1 / 25 : ℝ) *
          ((-(24 / 5 : ℝ) + Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * 3)) / (2 / 25 : ℝ)) ^ 2 +
        (5 - (1 / 5 : ℝ)) *
          ((-(24 / 5 : ℝ) + Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * 3)) / (2 / 25 : ℝ)) +
        (140 + 3) =
        (25 / 4 : ℝ) * (Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * 3)) ^ 2 - 1 := by
      ring
    rw [hrew, hsq]
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold paperEq22Printed; norm_num
    · intro v
      unfold paperEq22Printed vSN
      constructor <;> intro hv <;> linarith
    · unfold detIzh vSN tonicSpikingParams; norm_num
    · unfold trIzh tonicSpikingParams; norm_num
  · unfold detIzh tonicSpikingParams
    norm_num
  · dsimp only
    set P1 := tonicSpikingParams 1
    set P2 := tonicSpikingParams 2
    have hD1 : eqDisc P1 = 12 / 25 := by
      change eqDisc (tonicSpikingParams 1) = 12 / 25
      unfold eqDisc tonicSpikingParams; norm_num
    have hs1_pos : 0 < Real.sqrt (eqDisc P1) := by
      rw [hD1]; positivity
    have hs1_gt : (1 / 2 : ℝ) < Real.sqrt (eqDisc P1) := by
      rw [hD1, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have htr1 : trIzh P1 (vMinus P1) < 0 := by
      rw [trIzh_vMinus]
      have ha1 : P1.a = 1 / 50 := rfl
      have hb1 : P1.b = 1 / 5 := rfl
      rw [ha1, hb1]
      linarith
    have hdet1 : 0 < detIzh P1 (vMinus P1) := by
      rw [detIzh_vMinus]
      have ha1 : P1.a = 1 / 50 := rfl
      rw [ha1]
      linarith
    have hD2 : eqDisc P2 = 8 / 25 := by
      change eqDisc (tonicSpikingParams 2) = 8 / 25
      unfold eqDisc tonicSpikingParams; norm_num
    have hs2_pos : 0 < Real.sqrt (eqDisc P2) := by
      rw [hD2]; positivity
    have hs2_lo : (5656 / 10000 : ℝ) < Real.sqrt (eqDisc P2) := by
      rw [hD2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5656 / 10000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs2_hi : Real.sqrt (eqDisc P2) < (5664 / 10000 : ℝ) := by
      rw [hD2, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5664 / 10000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro lam hlam
      unfold charPolyIzh at hlam
      by_contra hge
      have hge' : 0 ≤ lam := not_lt.mp hge
      have hsq : 0 ≤ lam ^ 2 := sq_nonneg lam
      have hmid : 0 ≤ -trIzh P1 (vMinus P1) * lam := by nlinarith
      linarith
    · rw [detIzh_vMinus]
      have ha2 : P2.a = 1 / 50 := rfl
      rw [ha2]
      linarith
    · unfold vPlus
      have hb2 : P2.b = 1 / 5 := rfl
      rw [hb2]
      linarith
    · unfold vPlus
      have hb2 : P2.b = 1 / 5 := rfl
      rw [hb2]
      linarith
  · norm_num

end BioProblems.IzhikevichNeuronChaosBifurcation
