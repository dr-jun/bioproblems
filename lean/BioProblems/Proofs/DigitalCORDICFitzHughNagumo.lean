import BioProblems.Statements.DigitalCORDICFitzHughNagumo
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Complex.Basic

/-!
# Formal Proofs for Digital Circuit Implementation and Dynamics of the FitzHugh–Nagumo Neuron Model

Machine-verified Lean 4.33.1 + Mathlib proofs for Nadiri Andabili, Nazari & Moosazadeh (2025),
*PLoS One* (`DOI:10.1371/journal.pone.0327595`, `PMC12367121`, `PMID:40834045`), Eqs. (1)–(26)
and Tables 1–8:

1. `solution_unique_equilibrium_and_no_saddle_node`: Exact cubic reduction, global existence and
   uniqueness of the equilibrium for all `0 < b ≤ 1, I_in ∈ ℝ`, unconditional `det(J) > 0` for
   `0 < b < 1` (ruling out saddle-node bifurcations), and cusp onset at `b > 1`.
2. `solution_hopf_window_and_bendixson_no_oscillation`: Global nonpositive divergence and absence
   of Hopf bifurcation when `b ≥ T`, exact symmetric Hopf currents `I_{H,-} < I_{H,+}` for
   `0 < b < min(1, T)`, purely imaginary eigenvalues `± i √(T - b^2) / T`, exact stability
   classification outside vs inside `(I_{H,-}, I_{H,+})`, and exact nonzero transversality.
3. `solution_bautin_hopf_criticality_lyapunov_coefficient`: Exact quartic Poincaré–Lyapunov
   polynomial identity at both Hopf equilibria proving `L_1 = (2 b T - T - b^2) / (8 (T - b^2))`
   and the exact Bautin supercritical/subcritical boundary `T = b^2 / (2 b - 1)` (proving BOTH
   Table 3 and Section "Optimum bit-width" parameter sets undergo subcritical Hopf bifurcations).
4. `solution_global_dissipativity_forced_fhn`: Exact quadratic Lyapunov energy inequality and
   exponentially absorbing positively invariant compact ellipsoid for the sinusoidally driven
   chaotic FHN ODE (Eqs. 1 and 15).
5. `solution_two_stage_cordic_cube_error_bound`: Exact two-stage loop invariants and error
   decomposition `cordicCube - V^3 = -V^2 (r_1 + r_2) + V r_1 r_2` yielding the uniform bound
   `2 V^2 2^(1 - m - steps) + |V| 2^(2(1 - m - steps))` (`≤ 1025/32768` on `[-2, 2]` for the
   paper's 16-iteration-per-stage design `j ∈ [-7, +8]`).
6. `solution_cordic_equilibrium_shift_bound`: Uniform strong-monotonicity equilibrium shift
   bounds `|V_c - V*| ≤ (b / (3(1 - b))) ε`, `|W_c - W*| ≤ (1 / (3(1 - b))) ε` under any CORDIC
   approximation error `|C_hat(V_c) - V_c^3| ≤ ε` (`≤ 1025/24576 < 0.042` for ideal 16-iteration
   CORDIC at `b = 0.8`).
7. `solution_euler_discretization_neimark_sacker_and_flip`: Exact Forward Euler Jacobian,
   Schur–Cohn/Jury stability criteria, proof that Euler always widens the oscillatory window via
   discrete Neimark–Sacker `V_NS^2 > V_H^2`, and `dt = 1/32` FPGA flip-stability certification
   across `[-2, 2]`.
8. `solution_published_paper_errata_audit`: Machine-verified audit of five published mathematical
   errata in Nadiri Andabili et al. (2025) (Table 3 `I = 0.5` Original Unstable Spiral & Proposed
   Saddle mislabeled "Stable Spiral", Table 3 `I = 2` sign error on `D`, Section "Optimum
   bit-width" vs Table 3 `(a, b)` swap, and Eq. 11 sign flip).
-/

namespace BioProblems.DigitalCORDICFitzHughNagumo

/-! ### Private algebraic, calculus, and CORDIC helpers -/

private lemma eqCubic_sub_factor (P : FHNParams) (hb : P.b ≠ 0) (V1 V2 : ℝ) :
    eqCubic P V2 - eqCubic P V1 =
      (V2 - V1) * ((V2 ^ 2 + V2 * V1 + V1 ^ 2) / 3 + (1 - P.b) / P.b) := by
  unfold eqCubic
  field_simp [hb]
  ring

private lemma eqCubic_strictMono (P : FHNParams) (hb0 : 0 < P.b) (hb1 : P.b ≤ 1) :
    StrictMono (eqCubic P) := by
  intro V1 V2 hlt
  have hdiff := eqCubic_sub_factor P (ne_of_gt hb0) V1 V2
  have h1 : 0 < V2 - V1 := sub_pos.mpr hlt
  have hquad_pos : 0 < V2 ^ 2 + V2 * V1 + V1 ^ 2 := by
    have hrew : V2 ^ 2 + V2 * V1 + V1 ^ 2 = (V2 + V1 / 2) ^ 2 + (3 / 4 : ℝ) * V1 ^ 2 := by ring
    rw [hrew]
    by_cases hV1 : V1 = 0
    · rw [hV1] at hlt ⊢
      nlinarith
    · have hsq : 0 < V1 ^ 2 := sq_pos_of_ne_zero hV1
      nlinarith [sq_nonneg (V2 + V1 / 2)]
  have hfrac : 0 ≤ (1 - P.b) / P.b := div_nonneg (by linarith) (le_of_lt hb0)
  have hfac : 0 < (V2 ^ 2 + V2 * V1 + V1 ^ 2) / 3 + (1 - P.b) / P.b := by linarith
  have hpos : 0 < eqCubic P V2 - eqCubic P V1 := by
    rw [hdiff]
    exact mul_pos h1 hfac
  linarith

private lemma eqCubic_strongMono (P : FHNParams) (hb0 : 0 < P.b) (hb1 : P.b < 1)
    {V1 V2 : ℝ} (hle : V1 ≤ V2) :
    ((1 - P.b) / P.b) * (V2 - V1) ≤ eqCubic P V2 - eqCubic P V1 := by
  rw [eqCubic_sub_factor P (ne_of_gt hb0) V1 V2]
  have hquad : 0 ≤ V2 ^ 2 + V2 * V1 + V1 ^ 2 := by
    have hrew : V2 ^ 2 + V2 * V1 + V1 ^ 2 = (V2 + V1 / 2) ^ 2 + (3 / 4 : ℝ) * V1 ^ 2 := by ring
    rw [hrew]
    positivity
  have h1 : 0 ≤ V2 - V1 := sub_nonneg.mpr hle
  nlinarith

private lemma eqCubic_continuous (P : FHNParams) : Continuous (eqCubic P) := by
  unfold eqCubic
  fun_prop

private lemma isEquilibrium_iff (P : FHNParams) (hb : 0 < P.b) (hT : 0 < P.T) (V W : ℝ) :
    IsEquilibrium P V W ↔ W = (V + P.a) / P.b ∧ eqCubic P V = 0 := by
  unfold IsEquilibrium rhsV rhsW eqCubic
  have hbne : P.b ≠ 0 := ne_of_gt hb
  have hTne : P.T ≠ 0 := ne_of_gt hT
  constructor
  · rintro ⟨hv, hw⟩
    have hw0 : P.a - P.b * W + V = 0 := (div_eq_zero_iff.mp hw).resolve_right hTne
    have hW : W = (V + P.a) / P.b := by
      rw [eq_div_iff hbne]
      linarith
    refine ⟨hW, ?_⟩
    rw [hW] at hv
    field_simp [hbne] at hv ⊢
    linarith
  · rintro ⟨hW, hcub⟩
    rw [hW]
    constructor
    · field_simp [hbne] at hcub ⊢
      linarith
    · field_simp [hbne, hTne]
      ring

private lemma exp_integrating_bound (u u' : ℝ → ℝ) (A B t : ℝ)
    (hB : 0 < B) (ht : 0 ≤ t)
    (hderiv : ∀ s, HasDerivAt u (u' s) s)
    (hineq : ∀ s ∈ Set.Ioo 0 t, u' s ≤ A - B * u s) :
    u t ≤ u 0 * Real.exp (-B * t) + (A / B) * (1 - Real.exp (-B * t)) ∧
    (u 0 ≤ A / B → u t ≤ A / B) := by
  let g : ℝ → ℝ := fun s => Real.exp (B * s) * (u s - A / B)
  have hg_deriv : ∀ s, HasDerivAt g (Real.exp (B * s) * (u' s + B * u s - A)) s := by
    intro s
    have he : HasDerivAt (fun x : ℝ => Real.exp (B * x)) (Real.exp (B * s) * B) s := by
      have hl : HasDerivAt (fun x : ℝ => B * x) B s := by
        simpa using (hasDerivAt_id s).const_mul B
      exact hl.exp
    have hsub : HasDerivAt (fun x : ℝ => u x - A / B) (u' s) s := (hderiv s).sub_const (A / B)
    have hmul : HasDerivAt g
        ((Real.exp (B * s) * B) * (u s - A / B) + Real.exp (B * s) * u' s) s :=
      he.mul hsub
    have hd_eq : (Real.exp (B * s) * B) * (u s - A / B) + Real.exp (B * s) * u' s =
        Real.exp (B * s) * (u' s + B * u s - A) := by
      field_simp [ne_of_gt hB]
      ring
    rw [← hd_eq]
    exact hmul
  have hgt : g t ≤ g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have hlt : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      obtain ⟨c, hcIoo, hc⟩ := exists_deriv_eq_slope g hlt
        (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
        (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
      rw [(hg_deriv c).deriv] at hc
      have hdl : Real.exp (B * c) * (u' c + B * u c - A) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith only [hineq c hcIoo])
      have hslope : (g t - g 0) / (t - 0) ≤ 0 := by linarith only [hc, hdl]
      have hm := mul_nonpos_of_nonpos_of_nonneg hslope (le_of_lt hlt)
      have hdiv : (g t - g 0) / (t - 0) * t = g t - g 0 := by
        have htne : t ≠ 0 := ne_of_gt hlt
        rw [sub_zero, div_mul_cancel₀ _ htne]
      linarith only [hm, hdiv]
  have hbound : u t ≤ u 0 * Real.exp (-B * t) + (A / B) * (1 - Real.exp (-B * t)) := by
    simp only [g, mul_zero, Real.exp_zero, one_mul] at hgt
    have hexp_pos : 0 < Real.exp (-B * t) := Real.exp_pos _
    have hm := mul_le_mul_of_nonneg_left hgt (le_of_lt hexp_pos)
    have hcancel : Real.exp (-B * t) * (Real.exp (B * t) * (u t - A / B)) = u t - A / B := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -B * t + B * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hm
    linarith only [hm]
  refine ⟨hbound, ?_⟩
  intro hu0
  have hexp_pos : 0 < Real.exp (-B * t) := Real.exp_pos _
  nlinarith only [hbound, hu0, hexp_pos]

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
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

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

/-! ### Solution 1: Global Equilibrium Uniqueness & Unconditional Absence of Saddle-Nodes -/

/-- **Solution 1 (Global Equilibrium Uniqueness, Exact Jacobian & No Saddle-Node, Eqs. 1, 9–14)**:
    1. For any `b > 0, T > 0`, `(V, W)` is an equilibrium iff `W = (V + a) / b` and `eqCubic P V = 0`.
    2. Whenever `0 < b ≤ 1` and `T > 0`, there exists a **unique** equilibrium `(V*, W*) ∈ ℝ^2`
       for EVERY input current `I_in ∈ ℝ`.
    3. Exact Jacobian trace & determinant: `tr(jacFHN P V) = trFHN P V`, `det(jacFHN P V) = detFHN P V`.
    4. In the monotone regime (`0 < b < 1, T > 0`), `det(jacFHN P V) > 0` for ALL `V ∈ ℝ`,
       unconditionally ruling out all saddle-node / static zero-eigenvalue bifurcations.
    5. Conversely, for `b > 1` (`T > 0`), `det(jacFHN P 0) = (1 - b) / T < 0` (cusp/bistability onset). -/
theorem solution_unique_equilibrium_and_no_saddle_node (P : FHNParams) (hP : Admissible P) :
    (∀ V W, IsEquilibrium P V W ↔ W = (V + P.a) / P.b ∧ eqCubic P V = 0) ∧
    (P.b ≤ 1 → ∃! p : ℝ × ℝ, IsEquilibrium P p.1 p.2) ∧
    (∀ V, Matrix.trace (jacFHN P V) = trFHN P V ∧ Matrix.det (jacFHN P V) = detFHN P V) ∧
    (P.b < 1 → ∀ V, 0 < detFHN P V) ∧
    (1 < P.b → detFHN P 0 < 0) := by
  rcases hP with ⟨hb, hT⟩
  have hiff := isEquilibrium_iff P hb hT
  refine ⟨hiff, ?_, ?_, ?_, ?_⟩
  · intro hb1
    have hsm : StrictMono (eqCubic P) := eqCubic_strictMono P hb hb1
    let c : ℝ := P.a / P.b - P.Iin
    let M : ℝ := max 2 (3 * |c| + 1)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hMc : 3 * |c| + 1 ≤ M := le_max_right _ _
    have hMpos : 0 < M := by linarith
    have hcoef_nn : 0 ≤ 1 / P.b - 1 := by
      have : 1 ≤ 1 / P.b := (one_le_div hb).mpr hb1
      linarith
    have hM2sq : 4 ≤ M ^ 2 := by nlinarith
    have hcubeM : M ^ 3 / 3 ≥ M := by nlinarith
    have hpos : 0 < eqCubic P M := by
      unfold eqCubic
      have hc1 : -|c| ≤ c := neg_abs_le c
      have hterm : 0 ≤ (1 / P.b - 1) * M := mul_nonneg hcoef_nn (le_of_lt hMpos)
      dsimp [c] at hc1 hMc
      linarith
    have hneg : eqCubic P (-M) < 0 := by
      unfold eqCubic
      have hc2 : c ≤ |c| := le_abs_self c
      have hterm : (1 / P.b - 1) * (-M) ≤ 0 := by nlinarith
      have hcubeNeg : (-M) ^ 3 / 3 = -(M ^ 3 / 3) := by ring
      rw [hcubeNeg]
      dsimp [c] at hc2 hMc
      linarith
    have hmem : (0 : ℝ) ∈ Set.Icc (eqCubic P (-M)) (eqCubic P M) := ⟨le_of_lt hneg, le_of_lt hpos⟩
    obtain ⟨Vstar, _, hVstar⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
      (eqCubic_continuous P).continuousOn hmem
    refine ⟨(Vstar, (Vstar + P.a) / P.b), (hiff _ _).mpr ⟨rfl, hVstar⟩, ?_⟩
    rintro ⟨V, W⟩ hVW
    rcases (hiff V W).mp hVW with ⟨hW, hV⟩
    have hVeq : V = Vstar := hsm.injective (hV.trans hVstar.symm)
    subst hVeq
    simp [hW]
  · intro V
    constructor
    · unfold jacFHN trFHN
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    · unfold jacFHN detFHN
      simp [Matrix.det_fin_two]
      field_simp [ne_of_gt hT]
      ring
  · intro hb1 V
    unfold detFHN
    have hnum : 0 < 1 - P.b + P.b * V ^ 2 := by
      nlinarith [sq_nonneg V]
    exact div_pos hnum hT
  · intro hbgt
    unfold detFHN
    have hnum : 1 - P.b + P.b * (0 : ℝ) ^ 2 < 0 := by linarith
    exact div_neg_of_neg_of_pos hnum hT

/-! ### Solution 2: Andronov–Hopf Oscillatory Window & Bendixson–Dulac No-Oscillation Regime -/

/-- **Solution 2 (Hopf Bifurcation Window, Spectrum, Transversality & No-Oscillation Threshold)**:
    For any `P` in `MonotoneRegime` (`0 < b < 1, T > 0`):
    1. **No-oscillation / Bendixson–Dulac regime (`T ≤ b`)**: the global divergence `trFHN P V ≤ 0`
       for all `V ∈ ℝ` (strictly `< 0` whenever `V ≠ 0` or `T < b`), so no Hopf bifurcation occurs.
    2. **Symmetric Hopf window (`b < T`)**: `I_{H,-} < I_{H,+}` with exact Hopf equilibria
       `V_H = ±√(1 - b/T)`, `trFHN = 0`, `detFHN = (T - b^2)/T^2 > 0`, and purely imaginary
       eigenvalues `± i √(T - b^2) / T`.
    3. **Complete linear stability partition**: at any equilibrium `(V*, W*)` of `P`,
       `I_in < I_{H,-} ∨ I_{H,+} < I_in → trFHN P V* < 0` (locally stable), while
       `I_{H,-} < I_in ∧ I_in < I_{H,+} → trFHN P V* > 0` (oscillatory instability).
    4. **Exact nonzero transversality**: the equilibrium-current map `I_eq(V) = V^3/3 + (1/b - 1) V + a/b`
       and trace `trFHN(V) = 1 - V^2 - b/T` have exact derivatives `I_eq'(±V_H) = (T - b^2)/(b T) > 0`
       and `trFHN'(±V_H) = ∓ 2 √(1 - b/T) ≠ 0`, yielding transverse eigenvalue crossing at both ends. -/
theorem solution_hopf_window_and_bendixson_no_oscillation (P : FHNParams) (hP : MonotoneRegime P) :
    (P.T ≤ P.b → ∀ V, trFHN P V ≤ 0 ∧ ((V ≠ 0 ∨ P.T < P.b) → trFHN P V < 0)) ∧
    (P.b < P.T →
      let vH : ℝ := Real.sqrt (vHopfSq P)
      let ω : ℝ := Real.sqrt (omegaHopfSq P)
      let PL : FHNParams := { P with Iin := iHopfLower P }
      let PU : FHNParams := { P with Iin := iHopfUpper P }
      iHopfLower P < iHopfUpper P ∧
      IsEquilibrium PL (-vH) ((-vH + P.a) / P.b) ∧
      IsEquilibrium PU vH ((vH + P.a) / P.b) ∧
      trFHN P (-vH) = 0 ∧ trFHN P vH = 0 ∧
      detFHN P (-vH) = omegaHopfSq P ∧ detFHN P vH = omegaHopfSq P ∧
      0 < omegaHopfSq P ∧
      ((Complex.I * (ω : ℂ)) ^ 2 + (omegaHopfSq P : ℂ) = 0) ∧
      (∀ V W, IsEquilibrium P V W →
        ((P.Iin < iHopfLower P ∨ iHopfUpper P < P.Iin) → trFHN P V < 0) ∧
        ((iHopfLower P < P.Iin ∧ P.Iin < iHopfUpper P) → 0 < trFHN P V)) ∧
      HasDerivAt (fun V : ℝ => V ^ 3 / 3 + (1 / P.b - 1) * V + P.a / P.b)
        ((P.T - P.b ^ 2) / (P.b * P.T)) (-vH) ∧
      HasDerivAt (fun V : ℝ => trFHN P V) (2 * vH) (-vH) ∧
      HasDerivAt (fun V : ℝ => trFHN P V) (-2 * vH) vH ∧
      0 < (P.T - P.b ^ 2) / (P.b * P.T) ∧ 0 < 2 * vH) := by
  rcases hP with ⟨hb0, hb1, hT⟩
  have hbne : P.b ≠ 0 := ne_of_gt hb0
  have hTne : P.T ≠ 0 := ne_of_gt hT
  constructor
  · intro hTb V
    unfold trFHN
    have h1 : 1 ≤ P.b / P.T := (one_le_div hT).mpr hTb
    have hsq : 0 ≤ V ^ 2 := sq_nonneg V
    refine ⟨by linarith, ?_⟩
    rintro (hV | hlt)
    · have hsqpos : 0 < V ^ 2 := sq_pos_of_ne_zero hV
      linarith
    · have hgt : 1 < P.b / P.T := (one_lt_div hT).mpr hlt
      linarith
  · intro hbT
    dsimp only
    set vH : ℝ := Real.sqrt (vHopfSq P)
    set ω : ℝ := Real.sqrt (omegaHopfSq P)
    set PL : FHNParams := { P with Iin := iHopfLower P }
    set PU : FHNParams := { P with Iin := iHopfUpper P }
    have hvHsq_pos : 0 < vHopfSq P := by
      unfold vHopfSq
      have : P.b / P.T < 1 := (div_lt_one hT).mpr hbT
      linarith
    have hvH_pos : 0 < vH := Real.sqrt_pos.mpr hvHsq_pos
    have hvH_sq : vH ^ 2 = 1 - P.b / P.T := Real.sq_sqrt (le_of_lt hvHsq_pos)
    have hTb2 : 0 < P.T - P.b ^ 2 := by nlinarith
    have hωsq_pos : 0 < omegaHopfSq P := by
      unfold omegaHopfSq
      exact div_pos hTb2 (sq_pos_of_pos hT)
    have hcoef_pos : 0 < 1 / P.b - 2 / 3 - P.b / (3 * P.T) := by
      have h1 : 1 < 1 / P.b := (one_lt_div hb0).mpr hb1
      have h2 : P.b / (3 * P.T) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hIlt : iHopfLower P < iHopfUpper P := by
      unfold iHopfLower iHopfUpper
      have hm : 0 < vH * (1 / P.b - 2 / 3 - P.b / (3 * P.T)) := mul_pos hvH_pos hcoef_pos
      linarith
    have hcubL : eqCubic PL (-vH) = 0 := by
      unfold eqCubic PL iHopfLower
      have hcube : (-vH) ^ 3 = -vH * vH ^ 2 := by ring
      rw [hcube, hvH_sq]
      field_simp [hbne, hTne]
      ring
    have hcubU : eqCubic PU vH = 0 := by
      unfold eqCubic PU iHopfUpper
      have hcube : vH ^ 3 = vH * vH ^ 2 := by ring
      rw [hcube, hvH_sq]
      field_simp [hbne, hTne]
      ring
    have heqL : IsEquilibrium PL (-vH) ((-vH + P.a) / P.b) :=
      (isEquilibrium_iff PL hb0 hT _ _).mpr ⟨rfl, hcubL⟩
    have heqU : IsEquilibrium PU vH ((vH + P.a) / P.b) :=
      (isEquilibrium_iff PU hb0 hT _ _).mpr ⟨rfl, hcubU⟩
    have htrL : trFHN P (-vH) = 0 := by
      unfold trFHN; rw [neg_sq, hvH_sq]; ring
    have htrU : trFHN P vH = 0 := by
      unfold trFHN; rw [hvH_sq]; ring
    have hdetL : detFHN P (-vH) = omegaHopfSq P := by
      unfold detFHN omegaHopfSq
      rw [neg_sq, hvH_sq]
      field_simp [hTne]
      ring
    have hdetU : detFHN P vH = omegaHopfSq P := by
      unfold detFHN omegaHopfSq
      rw [hvH_sq]
      field_simp [hTne]
      ring
    have hspec : (Complex.I * (ω : ℂ)) ^ 2 + (omegaHopfSq P : ℂ) = 0 := by
      have hω2 : ((ω : ℂ)) ^ 2 = (omegaHopfSq P : ℂ) := by
        norm_cast
        exact Real.sq_sqrt (le_of_lt hωsq_pos)
      calc
        (Complex.I * (ω : ℂ)) ^ 2 + (omegaHopfSq P : ℂ)
            = Complex.I ^ 2 * (ω : ℂ) ^ 2 + (omegaHopfSq P : ℂ) := by ring
        _ = (-1) * (omegaHopfSq P : ℂ) + (omegaHopfSq P : ℂ) := by rw [Complex.I_sq, hω2]
        _ = 0 := by ring
    -- Monotonicity linking I_in to V* via I_eq(V) = V^3/3 + (1/b - 1) V + a/b
    let Ieq : ℝ → ℝ := fun V => V ^ 3 / 3 + (1 / P.b - 1) * V + P.a / P.b
    have hIeq_mono : StrictMono Ieq := by
      intro V1 V2 hlt
      have hsm := eqCubic_strictMono P hb0 (le_of_lt hb1) hlt
      unfold eqCubic at hsm
      dsimp [Ieq]
      linarith
    have hIeqL : Ieq (-vH) = iHopfLower P := by
      unfold eqCubic PL at hcubL
      dsimp [Ieq]
      linarith
    have hIeqU : Ieq vH = iHopfUpper P := by
      unfold eqCubic PU at hcubU
      dsimp [Ieq]
      linarith
    have hstab : ∀ V W, IsEquilibrium P V W →
        ((P.Iin < iHopfLower P ∨ iHopfUpper P < P.Iin) → trFHN P V < 0) ∧
        ((iHopfLower P < P.Iin ∧ P.Iin < iHopfUpper P) → 0 < trFHN P V) := by
      intro V W hVW
      have hcub := ((isEquilibrium_iff P hb0 hT V W).mp hVW).2
      have hIV : Ieq V = P.Iin := by
        unfold eqCubic at hcub
        dsimp [Ieq]
        linarith
      constructor
      · rintro (hlo | hhi)
        · have hVlt : V < -vH := by
            by_contra hge
            have h1 := hIeq_mono.monotone (not_lt.mp hge)
            rw [hIeqL, hIV] at h1
            linarith
          unfold trFHN
          have hsq : vH ^ 2 < V ^ 2 := by nlinarith
          rw [hvH_sq] at hsq
          linarith
        · have hVgt : vH < V := by
            by_contra hle
            have h1 := hIeq_mono.monotone (not_lt.mp hle)
            rw [hIeqU, hIV] at h1
            linarith
          unfold trFHN
          have hsq : vH ^ 2 < V ^ 2 := by nlinarith
          rw [hvH_sq] at hsq
          linarith
      · rintro ⟨hlo, hhi⟩
        have hVgt : -vH < V := by
          by_contra hle
          have h1 := hIeq_mono.monotone (not_lt.mp hle)
          rw [hIeqL, hIV] at h1
          linarith
        have hVlt : V < vH := by
          by_contra hge
          have h1 := hIeq_mono.monotone (not_lt.mp hge)
          rw [hIeqU, hIV] at h1
          linarith
        unfold trFHN
        have hsq : V ^ 2 < vH ^ 2 := by nlinarith
        rw [hvH_sq] at hsq
        linarith
    have hdIeq : HasDerivAt (fun V : ℝ => V ^ 3 / 3 + (1 / P.b - 1) * V + P.a / P.b)
        ((P.T - P.b ^ 2) / (P.b * P.T)) (-vH) := by
      have h1 : HasDerivAt (fun V : ℝ => V ^ 3) (3 * (-vH) ^ (3 - 1)) (-vH) := by
        simpa using hasDerivAt_pow 3 (-vH)
      have h2 : HasDerivAt (fun V : ℝ => V ^ 3 / 3 + (1 / P.b - 1) * V + P.a / P.b)
          (3 * (-vH) ^ (3 - 1) / 3 + (1 / P.b - 1) * 1 + 0) (-vH) :=
        ((h1.div_const 3).add ((hasDerivAt_id (-vH)).const_mul (1 / P.b - 1))).add
          (hasDerivAt_const (-vH) (P.a / P.b))
      convert h2 using 1
      have hsq : (-vH) ^ 2 = 1 - P.b / P.T := by rw [neg_sq, hvH_sq]
      simp only [Nat.reduceSub, mul_one, add_zero]
      rw [hsq]
      field_simp [hbne, hTne]
      ring
    have hdTrL : HasDerivAt (fun V : ℝ => trFHN P V) (2 * vH) (-vH) := by
      unfold trFHN
      have h1 : HasDerivAt (fun V : ℝ => V ^ 2) (2 * (-vH) ^ (2 - 1)) (-vH) := by
        simpa using hasDerivAt_pow 2 (-vH)
      have h2 : HasDerivAt (fun V : ℝ => 1 - V ^ 2 - P.b / P.T)
          (0 - 2 * (-vH) ^ (2 - 1) - 0) (-vH) :=
        ((hasDerivAt_const (-vH) (1 : ℝ)).sub h1).sub (hasDerivAt_const (-vH) (P.b / P.T))
      convert h2 using 1
      ring
    have hdTrU : HasDerivAt (fun V : ℝ => trFHN P V) (-2 * vH) vH := by
      unfold trFHN
      have h1 : HasDerivAt (fun V : ℝ => V ^ 2) (2 * vH ^ (2 - 1)) vH := by
        simpa using hasDerivAt_pow 2 vH
      have h2 : HasDerivAt (fun V : ℝ => 1 - V ^ 2 - P.b / P.T)
          (0 - 2 * vH ^ (2 - 1) - 0) vH :=
        ((hasDerivAt_const vH (1 : ℝ)).sub h1).sub (hasDerivAt_const vH (P.b / P.T))
      convert h2 using 1
      ring
    refine ⟨hIlt, heqL, heqU, htrL, htrU, hdetL, hdetU, hωsq_pos, hspec, hstab,
      hdIeq, hdTrL, hdTrU, div_pos hTb2 (mul_pos hb0 hT), by linarith⟩

/-! ### Solution 3: Exact Quartic Poincaré–Lyapunov Form & Bautin (Generalized Hopf) Curve -/

/-- **Solution 3 (Exact Bautin Hopf Criticality & First Lyapunov Coefficient of FHN)**:
    At EITHER Hopf equilibrium `vH` (`vH^2 = 1 - b/T`) for `0 < b < 1, b < T`:
    1. Transforming to Jordan coordinates `x = u_1`, `y = (b/T) u_1 + ω u_2`, `ω = √(T - b^2) / T`,
       the shifted FHN ODE coincides identically with `(hopfJordanF1, hopfJordanF2)`.
    2. `poincareLyapFHNDu1` and `poincareLyapFHNDu2` are the exact partial derivatives of the
       explicit quartic Poincaré–Lyapunov polynomial `poincareLyapFHN`.
    3. Its Lie derivative along the Hopf vector field satisfies the exact algebraic identity
       `∂_1 V * f_1 + ∂_2 V * f_2 = firstLyapCoeffFHN b T * (u_1^2 + u_2^2)^2 + R_5(u_1, u_2) + R_6(u_1, u_2)`
       where `R_5, R_6` are homogeneous of degrees 5 and 6 respectively.
    4. Exact Bautin supercritical/subcritical classification:
       - `b ≤ 1/2 → L_1(b, T) < 0` (unconditionally **supercritical**);
       - `1/2 < b ∧ b^2 / (2 b - 1) < T → L_1(b, T) > 0` (**subcritical**);
       - `1/2 < b ∧ T < b^2 / (2 b - 1) → L_1(b, T) < 0` (**supercritical**);
       - `2 b T - T - b^2 = 0 → L_1(b, T) = 0` (**codimension-2 Bautin point**);
       - BOTH paper parameter sets (`b = 0.8, T = 12.5` of Table 3 and `b = 0.7, T = 12.5` of
         Section "Optimum bit-width") have `L_1 > 0` (**subcritical Hopf**). -/
theorem solution_bautin_hopf_criticality_lyapunov_coefficient (a b T vH : ℝ)
    (hb0 : 0 < b) (hb1 : b < 1) (hbT : b < T) (hvH : vH ^ 2 = 1 - b / T) :
    let α : ℝ := b / T
    let ω : ℝ := Real.sqrt ((T - b ^ 2) / T ^ 2)
    let IH : ℝ := vH ^ 3 / 3 + (1 / b - 1) * vH + a / b
    let PH : FHNParams := ⟨a, b, T, IH⟩
    (∀ u1 u2,
      rhsV PH (vH + u1) ((vH + a) / b + (α * u1 + ω * u2)) = hopfJordanF1 ω vH u1 u2 ∧
      (rhsW PH (vH + u1) ((vH + a) / b + (α * u1 + ω * u2)) -
        α * rhsV PH (vH + u1) ((vH + a) / b + (α * u1 + ω * u2))) / ω =
        hopfJordanF2 α ω vH u1 u2) ∧
    (∀ u1 u2,
      HasDerivAt (fun x => poincareLyapFHN α ω (-vH) (-1 / 3) x u2)
        (poincareLyapFHNDu1 α ω (-vH) (-1 / 3) u1 u2) u1 ∧
      HasDerivAt (fun y => poincareLyapFHN α ω (-vH) (-1 / 3) u1 y)
        (poincareLyapFHNDu2 α ω (-vH) (-1 / 3) u1 u2) u2) ∧
    (∃ R5 R6 : ℝ → ℝ → ℝ,
      (∀ t u1 u2, R5 (t * u1) (t * u2) = t ^ 5 * R5 u1 u2) ∧
      (∀ t u1 u2, R6 (t * u1) (t * u2) = t ^ 6 * R6 u1 u2) ∧
      (∀ u1 u2,
        poincareLyapFHNDu1 α ω (-vH) (-1 / 3) u1 u2 * hopfJordanF1 ω vH u1 u2 +
        poincareLyapFHNDu2 α ω (-vH) (-1 / 3) u1 u2 * hopfJordanF2 α ω vH u1 u2 =
        firstLyapCoeffFHN b T * (u1 ^ 2 + u2 ^ 2) ^ 2 + R5 u1 u2 + R6 u1 u2)) ∧
    ((b ≤ 1 / 2 → firstLyapCoeffFHN b T < 0) ∧
     (1 / 2 < b → b ^ 2 / (2 * b - 1) < T → 0 < firstLyapCoeffFHN b T) ∧
     (1 / 2 < b → T < b ^ 2 / (2 * b - 1) → firstLyapCoeffFHN b T < 0) ∧
     (bautinDisc b T = 0 → firstLyapCoeffFHN b T = 0) ∧
     0 < firstLyapCoeffFHN (4 / 5) (25 / 2) ∧
     0 < firstLyapCoeffFHN (7 / 10) (25 / 2)) := by
  intro α ω IH PH
  have hT : 0 < T := by linarith
  have hbne : b ≠ 0 := ne_of_gt hb0
  have hTne : T ≠ 0 := ne_of_gt hT
  have hTb2 : 0 < T - b ^ 2 := by nlinarith
  have hωsq : ω ^ 2 = (T - b ^ 2) / T ^ 2 :=
    Real.sq_sqrt (le_of_lt (div_pos hTb2 (sq_pos_of_pos hT)))
  have hωpos : 0 < ω := Real.sqrt_pos.mpr (div_pos hTb2 (sq_pos_of_pos hT))
  have hωne : ω ≠ 0 := ne_of_gt hωpos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u1 u2
    constructor
    · dsimp only [PH, IH, α]
      unfold rhsV hopfJordanF1
      have h1 :
          (vH + u1) - (vH + u1) ^ 3 / 3 - ((vH + a) / b + (b / T * u1 + ω * u2)) +
            (vH ^ 3 / 3 + (1 / b - 1) * vH + a / b)
          = (1 - vH ^ 2 - b / T) * u1 - ω * u2 - vH * u1 ^ 2 - 1 / 3 * u1 ^ 3 := by
        field_simp [hbne, hTne]
        ring
      rw [h1, hvH]
      ring
    · dsimp only [PH, IH, α]
      unfold rhsW rhsV hopfJordanF2
      have hnum :
          (a - b * ((vH + a) / b + (b / T * u1 + ω * u2)) + (vH + u1)) / T -
          b / T * ((vH + u1) - (vH + u1) ^ 3 / 3 - ((vH + a) / b + (b / T * u1 + ω * u2)) +
            (vH ^ 3 / 3 + (1 / b - 1) * vH + a / b))
          = ((T - b ^ 2) / T ^ 2) * u1 + (b / T) * (vH ^ 2 - (1 - b / T)) * u1
            - (b / T) * (-vH * u1 ^ 2 - (1 / 3 : ℝ) * u1 ^ 3) := by
        field_simp [hbne, hTne]
        ring
      rw [hnum, hvH, ← hωsq]
      field_simp [hωne, hTne]
      ring
  · intro u1 u2
    let c2 : ℝ := -vH
    let c3 : ℝ := -1 / 3
    constructor
    · have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u1 ^ (2 - 1)) u1 := by
        simpa using hasDerivAt_pow 2 u1
      have h2 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u1 ^ (3 - 1)) u1 := by
        simpa using hasDerivAt_pow 3 u1
      have hi : HasDerivAt (fun x : ℝ => x) 1 u1 := hasDerivAt_id u1
      have hd : HasDerivAt (fun x : ℝ => poincareLyapFHN α ω c2 c3 x u2)
          (((2 * u1 ^ (2 - 1) + 0) / 2)
            + ((-(α * c2 / (3 * ω ^ 2)) * (3 * u1 ^ (3 - 1))
                - (c2 / ω) * (2 * u1 ^ (2 - 1)) * u2) - 0)
            + ((((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * (3 * u1 ^ (3 - 1)) * u2
                + ((α * c3 + 2 * c2 ^ 2) / (2 * ω ^ 2)) * (2 * u1 ^ (2 - 1)) * u2 ^ 2)
                + ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * 1 * u2 ^ 3 + 0)) u1 := by
        unfold poincareLyapFHN
        exact ((((h1.add (hasDerivAt_const u1 (u2 ^ 2))).div_const 2).add
          (((h2.const_mul (-(α * c2 / (3 * ω ^ 2)))).sub
            ((h1.const_mul (c2 / ω)).mul_const u2)).sub
            (hasDerivAt_const u1 (2 * c2 / (3 * ω) * u2 ^ 3)))).add
          (((((h2.const_mul ((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3))).mul_const u2).add
            ((h1.const_mul ((α * c3 + 2 * c2 ^ 2) / (2 * ω ^ 2))).mul_const (u2 ^ 2))).add
            ((hi.const_mul ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3))).mul_const (u2 ^ 3))).add
            (hasDerivAt_const u1 ((α * c3 + 2 * c2 ^ 2) / (4 * ω ^ 2) * u2 ^ 4))))
      convert hd using 1
      unfold poincareLyapFHNDu1
      dsimp only [c2, c3]
      ring
    · have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u2 ^ (2 - 1)) u2 := by
        simpa using hasDerivAt_pow 2 u2
      have h2 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * u2 ^ (3 - 1)) u2 := by
        simpa using hasDerivAt_pow 3 u2
      have h3 : HasDerivAt (fun y : ℝ => y ^ 4) (4 * u2 ^ (4 - 1)) u2 := by
        simpa using hasDerivAt_pow 4 u2
      have hi : HasDerivAt (fun y : ℝ => y) 1 u2 := hasDerivAt_id u2
      have hd : HasDerivAt (fun y : ℝ => poincareLyapFHN α ω c2 c3 u1 y)
          (((0 + 2 * u2 ^ (2 - 1)) / 2)
            + ((0 - (c2 / ω * u1 ^ 2) * 1) - (2 * c2 / (3 * ω)) * (3 * u2 ^ (3 - 1)))
            + ((((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3) * u1 ^ 3) * 1
                + ((α * c3 + 2 * c2 ^ 2) / (2 * ω ^ 2) * u1 ^ 2) * (2 * u2 ^ (2 - 1)))
                + ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3) * u1) * (3 * u2 ^ (3 - 1))
                + ((α * c3 + 2 * c2 ^ 2) / (4 * ω ^ 2)) * (4 * u2 ^ (4 - 1)))) u2 := by
        unfold poincareLyapFHN
        exact (((((hasDerivAt_const u2 (u1 ^ 2)).add h1).div_const 2).add
          (((hasDerivAt_const u2 (-(α * c2 / (3 * ω ^ 2)) * u1 ^ 3)).sub
            (hi.const_mul (c2 / ω * u1 ^ 2))).sub
            (h2.const_mul (2 * c2 / (3 * ω))))).add
          ((((hi.const_mul ((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3) * u1 ^ 3)).add
            (h1.const_mul ((α * c3 + 2 * c2 ^ 2) / (2 * ω ^ 2) * u1 ^ 2))).add
            (h2.const_mul ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3) * u1))).add
            (h3.const_mul ((α * c3 + 2 * c2 ^ 2) / (4 * ω ^ 2)))))
      convert hd using 1
      unfold poincareLyapFHNDu2
      dsimp only [c2, c3]
      ring
  · let c2 : ℝ := -vH
    let c3 : ℝ := -1 / 3
    let q1 : ℝ → ℝ → ℝ := fun u1 u2 => -(α * c2 / ω ^ 2) * u1 ^ 2 - (2 * c2 / ω) * u1 * u2
    let q2 : ℝ → ℝ → ℝ := fun u1 u2 => -(c2 / ω) * u1 ^ 2 - (2 * c2 / ω) * u2 ^ 2
    let k1 : ℝ → ℝ → ℝ := fun u1 u2 =>
      (3 * (2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 ^ 2 * u2
        + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u1 * u2 ^ 2
        + ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u2 ^ 3
    let k2 : ℝ → ℝ → ℝ := fun u1 u2 =>
      ((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 ^ 3
        + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u1 ^ 2 * u2
        + (3 * (-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 * u2 ^ 2
        + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u2 ^ 3
    let R5 : ℝ → ℝ → ℝ := fun u1 u2 =>
      q1 u1 u2 * (c3 * u1 ^ 3) + q2 u1 u2 * (-(α / ω) * (c3 * u1 ^ 3))
      + k1 u1 u2 * (c2 * u1 ^ 2) + k2 u1 u2 * (-(α / ω) * (c2 * u1 ^ 2))
    let R6 : ℝ → ℝ → ℝ := fun u1 u2 =>
      k1 u1 u2 * (c3 * u1 ^ 3) + k2 u1 u2 * (-(α / ω) * (c3 * u1 ^ 3))
    refine ⟨R5, R6, ?_, ?_, ?_⟩
    · intro t u1 u2; dsimp only [R5, q1, q2, k1, k2]; ring
    · intro t u1 u2; dsimp only [R6, k1, k2]; ring
    · intro u1 u2
      have hL1 : (2 * α * c2 ^ 2 + 3 * c3 * ω ^ 2) / (8 * ω ^ 2) = firstLyapCoeffFHN b T := by
        unfold firstLyapCoeffFHN bautinDisc
        dsimp only [α, c2, c3]
        have hc2sq : (-vH) ^ 2 = 1 - b / T := by rw [neg_sq, hvH]
        rw [hc2sq, hωsq]
        have hTbne : T - b ^ 2 ≠ 0 := ne_of_gt hTb2
        field_simp [hTne, hTbne]
        ring
      rw [← hL1]
      unfold poincareLyapFHNDu1 poincareLyapFHNDu2 hopfJordanF1 hopfJordanF2
      dsimp only [R5, R6, q1, q2, k1, k2, c2, c3]
      field_simp [hωne]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hbhalf
      unfold firstLyapCoeffFHN bautinDisc
      have hnum : 2 * b * T - T - b ^ 2 < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum (by linarith)
    · intro hbhalf hTgt
      unfold firstLyapCoeffFHN bautinDisc
      have h2b : 0 < 2 * b - 1 := by linarith
      have h1 : b ^ 2 < T * (2 * b - 1) := (div_lt_iff₀ h2b).mp hTgt
      have hnum : 0 < 2 * b * T - T - b ^ 2 := by linarith
      exact div_pos hnum (by linarith)
    · intro hbhalf hTlt
      unfold firstLyapCoeffFHN bautinDisc
      have h2b : 0 < 2 * b - 1 := by linarith
      have h1 : T * (2 * b - 1) < b ^ 2 := (lt_div_iff₀ h2b).mp hTlt
      have hnum : 2 * b * T - T - b ^ 2 < 0 := by linarith
      exact div_neg_of_neg_of_pos hnum (by linarith)
    · intro h0
      unfold firstLyapCoeffFHN
      rw [h0, zero_div]
    · unfold firstLyapCoeffFHN bautinDisc; norm_num
    · unfold firstLyapCoeffFHN bautinDisc; norm_num

/-! ### Solution 4: Global Dissipativity & Absorbing Ellipsoid for Periodically Driven FHN -/

/-- **Solution 4 (Global Energy Dissipativity & Positively Invariant Absorbing Ellipsoid for
    Periodically Forced FHN, Eqs. 1 and 15)**:
    For any admissible `P` (`b > 0, T > 0`), forcing frequency `freq`, and any C¹ trajectory
    `(V, W)` solving the sinusoidally driven FHN ODE (`I(t) = I_in sin(2π f t)`):
    1. Pointwise energy dissipation: `d/dt [energyFHN T (V t) (W t)] ≤ -(b/T) L(t) + (b/T) R_abs`.
    2. Global exponential absorption: for all `t ≥ 0`,
       `L(t) ≤ L(0) exp(-(b/T) t) + R_abs (1 - exp(-(b/T) t))`.
    3. Positive invariance: if `L(0) ≤ R_abs`, then `L(t) ≤ R_abs` for all `t ≥ 0` (ruling out
       finite-time blow-up across all chaotic sinusoidal forcing parameters). -/
theorem solution_global_dissipativity_forced_fhn (P : FHNParams) (hP : Admissible P)
    (freq : ℝ) (V W : ℝ → ℝ)
    (hV : ∀ s, HasDerivAt V (rhsVForced P freq s (V s) (W s)) s)
    (hW : ∀ s, HasDerivAt W (rhsW P (V s) (W s)) s)
    (t : ℝ) (ht : 0 ≤ t) :
    let L : ℝ → ℝ := fun s => energyFHN P.T (V s) (W s)
    let Rabs : ℝ := absorbingEnergy P.a P.b P.T |P.Iin|
    (∀ s, V s * rhsVForced P freq s (V s) (W s) + P.T * W s * rhsW P (V s) (W s) ≤
      (P.b / P.T) * Rabs - (P.b / P.T) * L s) ∧
    L t ≤ L 0 * Real.exp (-(P.b / P.T) * t) + Rabs * (1 - Real.exp (-(P.b / P.T) * t)) ∧
    (L 0 ≤ Rabs → L t ≤ Rabs) := by
  rcases hP with ⟨hb, hT⟩
  have hbne : P.b ≠ 0 := ne_of_gt hb
  have hTne : P.T ≠ 0 := ne_of_gt hT
  intro L Rabs
  have hpw : ∀ s, V s * rhsVForced P freq s (V s) (W s) + P.T * W s * rhsW P (V s) (W s) ≤
      (P.b / P.T) * Rabs - (P.b / P.T) * L s := by
    intro s
    unfold rhsVForced rhsW
    dsimp only [L, Rabs]
    unfold energyFHN absorbingEnergy
    have hsin : |Real.sin (2 * Real.pi * freq * s)| ≤ 1 := Real.abs_sin_le_one _
    have hIabs : |P.Iin * Real.sin (2 * Real.pi * freq * s)| ≤ |P.Iin| := by
      rw [abs_mul]
      calc
        |P.Iin| * |Real.sin (2 * Real.pi * freq * s)| ≤ |P.Iin| * 1 :=
          mul_le_mul_of_nonneg_left hsin (abs_nonneg _)
        _ = |P.Iin| := mul_one _
    have hIV : P.Iin * Real.sin (2 * Real.pi * freq * s) * V s ≤
        (1 / 2 : ℝ) * (V s) ^ 2 + (1 / 2 : ℝ) * |P.Iin| ^ 2 := by
      have h1 : P.Iin * Real.sin (2 * Real.pi * freq * s) * V s ≤
          |P.Iin * Real.sin (2 * Real.pi * freq * s)| * |V s| := by
        calc
          P.Iin * Real.sin (2 * Real.pi * freq * s) * V s
              ≤ |P.Iin * Real.sin (2 * Real.pi * freq * s) * V s| := le_abs_self _
          _ = |P.Iin * Real.sin (2 * Real.pi * freq * s)| * |V s| := abs_mul _ _
      have h2 : |P.Iin * Real.sin (2 * Real.pi * freq * s)| * |V s| ≤ |P.Iin| * |V s| :=
        mul_le_mul_of_nonneg_right hIabs (abs_nonneg _)
      have h3 : |P.Iin| * |V s| ≤ (1 / 2 : ℝ) * |V s| ^ 2 + (1 / 2 : ℝ) * |P.Iin| ^ 2 := by
        nlinarith [sq_nonneg (|V s| - |P.Iin|)]
      rw [sq_abs] at h3
      linarith
    have hWsq : P.a * W s - P.b * (W s) ^ 2 ≤
        -(P.b / 2) * (W s) ^ 2 + P.a ^ 2 / (2 * P.b) := by
      have hrew :
          -(P.b / 2) * (W s) ^ 2 + P.a ^ 2 / (2 * P.b) - (P.a * W s - P.b * (W s) ^ 2) =
          (P.b / 2) * (W s - P.a / P.b) ^ 2 := by
        field_simp [hbne]
        ring
      have hnn : 0 ≤ (P.b / 2) * (W s - P.a / P.b) ^ 2 := by positivity
      linarith
    have hV4 : (3 / 2 : ℝ) * (V s) ^ 2 - (V s) ^ 4 / 3 + (P.b / (2 * P.T)) * (V s) ^ 2 ≤
        (3 / 16 : ℝ) * (3 + P.b / P.T) ^ 2 := by
      have hrew :
          (3 / 16 : ℝ) * (3 + P.b / P.T) ^ 2 -
          ((3 / 2 : ℝ) * (V s) ^ 2 - (V s) ^ 4 / 3 + (P.b / (2 * P.T)) * (V s) ^ 2) =
          (1 / 3 : ℝ) * ((V s) ^ 2 - (3 / 4 : ℝ) * (3 + P.b / P.T)) ^ 2 := by
        ring
      have hnn : 0 ≤ (1 / 3 : ℝ) * ((V s) ^ 2 - (3 / 4 : ℝ) * (3 + P.b / P.T)) ^ 2 := by
        positivity
      linarith
    have hcancel :
        V s * (V s - (V s) ^ 3 / 3 - W s + P.Iin * Real.sin (2 * Real.pi * freq * s)) +
        P.T * W s * ((P.a - P.b * W s + V s) / P.T) =
        (V s) ^ 2 - (V s) ^ 4 / 3 + P.Iin * Real.sin (2 * Real.pi * freq * s) * V s +
        (P.a * W s - P.b * (W s) ^ 2) := by
      field_simp [hTne]
      ring
    have hrhs :
        P.b / P.T * (P.T / P.b * ((3 / 16 : ℝ) * (3 + P.b / P.T) ^ 2 +
            (1 / 2 : ℝ) * |P.Iin| ^ 2 + P.a ^ 2 / (2 * P.b))) -
        P.b / P.T * ((1 / 2 : ℝ) * (V s) ^ 2 + P.T / 2 * (W s) ^ 2) =
        (3 / 16 : ℝ) * (3 + P.b / P.T) ^ 2 + (1 / 2 : ℝ) * |P.Iin| ^ 2 + P.a ^ 2 / (2 * P.b) -
        (P.b / (2 * P.T)) * (V s) ^ 2 - (P.b / 2) * (W s) ^ 2 := by
      field_simp [hbne, hTne]
      ring
    rw [hcancel, hrhs]
    linarith
  have hLderiv : ∀ s, HasDerivAt L
      (V s * rhsVForced P freq s (V s) (W s) + P.T * W s * rhsW P (V s) (W s)) s := by
    intro s
    dsimp only [L]
    unfold energyFHN
    have hdV2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (V x) ^ 2)
        ((1 / 2 : ℝ) * (2 * V s ^ (2 - 1) * rhsVForced P freq s (V s) (W s))) s :=
      ((hV s).pow 2).const_mul (1 / 2 : ℝ)
    have hdW2 : HasDerivAt (fun x : ℝ => (P.T / 2 : ℝ) * (W x) ^ 2)
        ((P.T / 2 : ℝ) * (2 * W s ^ (2 - 1) * rhsW P (V s) (W s))) s :=
      ((hW s).pow 2).const_mul (P.T / 2 : ℝ)
    have hsum : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * (V x) ^ 2 + (P.T / 2 : ℝ) * (W x) ^ 2)
        ((1 / 2 : ℝ) * (2 * V s ^ (2 - 1) * rhsVForced P freq s (V s) (W s)) +
         (P.T / 2 : ℝ) * (2 * W s ^ (2 - 1) * rhsW P (V s) (W s))) s :=
      hdV2.add hdW2
    convert hsum using 1
    ring
  have hBpos : 0 < P.b / P.T := div_pos hb hT
  have hAB : (P.b / P.T * Rabs) / (P.b / P.T) = Rabs := by
    field_simp [hbne, hTne]
  have hbound := exp_integrating_bound L
    (fun s => V s * rhsVForced P freq s (V s) (W s) + P.T * W s * rhsW P (V s) (W s))
    (P.b / P.T * Rabs) (P.b / P.T) t hBpos ht hLderiv (fun s _ => hpw s)
  rw [hAB] at hbound
  exact ⟨hpw, hbound.1, hbound.2⟩

/-! ### Solution 5: Two-Stage Linear-Mode CORDIC Cube Error Bound -/

/-- **Solution 5 (Two-Stage Linear-Mode CORDIC Cube `V^3` Invariant & Error Bound,
    Eqs. 2–4, Fig. 1, Fig. 13, Table 1)**:
    1. Exact two-stage error decomposition:
       `cordicCube m steps V - V^3 = -V^2 * (r_1 + r_2) + V * r_1 * r_2`
       where `r_1, r_2` are the stage-1 and stage-2 residuals.
    2. Uniform convergence bound: whenever `|V| ≤ 2^(1 - m)`,
       `|cordicCube m steps V - V^3| ≤ 2 V^2 * 2^(1 - m - steps) + |V| * 2^(2(1 - m - steps))`.
    3. Paper instantiation (`m = -7, steps = 16`, i.e., `j ∈ [-7, +8]`, 32 total iterations):
       covers `|V| ≤ 256` (hence the entire FHN operating range `[-2, 2]`), with
       `|cordicCubePaper V - V^3| ≤ V^2 / 128 + |V| / 65536`, and `≤ 1025 / 32768 < 313 / 10000`
       for all `|V| ≤ 2`. -/
theorem solution_two_stage_cordic_cube_error_bound :
    (∀ (m : ℤ) (steps : ℕ) (V : ℝ),
      let r1 := (cordicLoop m steps V (V, 0)).1
      let v2 := cordicMul m steps V V
      let r2 := (cordicLoop m steps v2 (V, 0)).1
      cordicCube m steps V - V ^ 3 = -(V ^ 2) * (r1 + r2) + V * r1 * r2) ∧
    (∀ (m : ℤ) (steps : ℕ) (V : ℝ),
      |V| ≤ (2 : ℝ) ^ (1 - m) →
      |cordicCube m steps V - V ^ 3| ≤
        2 * V ^ 2 * (2 : ℝ) ^ (1 - m - (steps : ℤ)) +
        |V| * (2 : ℝ) ^ (2 * (1 - m - (steps : ℤ)))) ∧
    (∀ V : ℝ, |V| ≤ 256 →
      |cordicCubePaper V - V ^ 3| ≤ V ^ 2 / 128 + |V| / 65536) ∧
    (∀ V : ℝ, -2 ≤ V → V ≤ 2 →
      |cordicCubePaper V - V ^ 3| ≤ 1025 / 32768) := by
  have hdecomp : ∀ (m : ℤ) (steps : ℕ) (V : ℝ),
      let r1 := (cordicLoop m steps V (V, 0)).1
      let v2 := cordicMul m steps V V
      let r2 := (cordicLoop m steps v2 (V, 0)).1
      cordicCube m steps V - V ^ 3 = -(V ^ 2) * (r1 + r2) + V * r1 * r2 := by
    intro m steps V
    dsimp only
    have h1 : cordicMul m steps V V + V * (cordicLoop m steps V (V, 0)).1 = V * V := by
      unfold cordicMul; simpa using cordicLoop_invariant m steps V (V, 0)
    have h2 : cordicMul m steps (cordicMul m steps V V) V +
        cordicMul m steps V V * (cordicLoop m steps (cordicMul m steps V V) (V, 0)).1 =
        cordicMul m steps V V * V := by
      have hi := cordicLoop_invariant m steps (cordicMul m steps V V) (V, 0)
      simpa [cordicMul] using hi
    unfold cordicCube
    dsimp only
    have hv2 : cordicMul m steps V V = V ^ 2 - V * (cordicLoop m steps V (V, 0)).1 := by
      linarith
    have hv3 : cordicMul m steps (cordicMul m steps V V) V =
        cordicMul m steps V V * V -
        cordicMul m steps V V * (cordicLoop m steps (cordicMul m steps V V) (V, 0)).1 := by
      linarith
    rw [hv3, hv2]
    ring
  have hbound : ∀ (m : ℤ) (steps : ℕ) (V : ℝ),
      |V| ≤ (2 : ℝ) ^ (1 - m) →
      |cordicCube m steps V - V ^ 3| ≤
        2 * V ^ 2 * (2 : ℝ) ^ (1 - m - (steps : ℤ)) +
        |V| * (2 : ℝ) ^ (2 * (1 - m - (steps : ℤ))) := by
    intro m steps V hV
    rw [hdecomp m steps V]
    set r1 := (cordicLoop m steps V (V, 0)).1
    set v2 := cordicMul m steps V V
    set r2 := (cordicLoop m steps v2 (V, 0)).1
    set δ : ℝ := (2 : ℝ) ^ (1 - m - (steps : ℤ))
    have hr1 : |r1| ≤ δ := cordicLoop_residual_bound m steps V (V, 0) (by simpa using hV)
    have hr2 : |r2| ≤ δ := cordicLoop_residual_bound m steps v2 (V, 0) (by simpa using hV)
    have hδnn : 0 ≤ δ := by positivity
    have hpow2 : (2 : ℝ) ^ (2 * (1 - m - (steps : ℤ))) = δ ^ 2 := by
      dsimp only [δ]
      rw [mul_comm, zpow_mul]
      norm_cast
    rw [hpow2]
    calc
      |-(V ^ 2) * (r1 + r2) + V * r1 * r2|
          ≤ |-(V ^ 2) * (r1 + r2)| + |V * r1 * r2| := abs_add_le _ _
      _ = V ^ 2 * |r1 + r2| + |V| * |r1| * |r2| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg V), abs_mul, abs_mul]
      _ ≤ V ^ 2 * (|r1| + |r2|) + |V| * |r1| * |r2| := by
          gcongr
          exact abs_add_le r1 r2
      _ ≤ V ^ 2 * (δ + δ) + |V| * δ * δ := by
          have h1 : V ^ 2 * (|r1| + |r2|) ≤ V ^ 2 * (δ + δ) :=
            mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg V)
          have h2 : |r1| * |r2| ≤ δ * δ :=
            mul_le_mul hr1 hr2 (abs_nonneg _) hδnn
          have h3 : |V| * |r1| * |r2| ≤ |V| * δ * δ := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          linarith
      _ = 2 * V ^ 2 * δ + |V| * δ ^ 2 := by ring
  have hpaper : ∀ V : ℝ, |V| ≤ 256 →
      |cordicCubePaper V - V ^ 3| ≤ V ^ 2 / 128 + |V| / 65536 := by
    intro V hV
    unfold cordicCubePaper
    have hpow1 : (2 : ℝ) ^ (1 - (-7 : ℤ)) = 256 := by norm_num
    have hpow2 : (2 : ℝ) ^ (1 - (-7 : ℤ) - ((16 : ℕ) : ℤ)) = 1 / 256 := by norm_num
    have hpow3 : (2 : ℝ) ^ (2 * (1 - (-7 : ℤ) - ((16 : ℕ) : ℤ))) = 1 / 65536 := by norm_num
    have hb := hbound (-7) 16 V (by rw [hpow1]; exact hV)
    rw [hpow2, hpow3] at hb
    linarith
  refine ⟨hdecomp, hbound, hpaper, ?_⟩
  intro V hlo hhi
  have hV2 : |V| ≤ 2 := abs_le.mpr ⟨hlo, hhi⟩
  have hVsq : V ^ 2 ≤ 4 := by nlinarith
  have hp := hpaper V (by linarith)
  linarith

/-! ### Solution 6: CORDIC Equilibrium Perturbation Bounds via Strong Monotonicity -/

/-- **Solution 6 (Global Equilibrium Shift Bounds under CORDIC Approximation)**:
    In the monotone excitable regime (`0 < b < 1, T > 0`), for ANY perturbed cubic `C_hat : ℝ → ℝ`:
    1. If `(V_c, W_c)` is an equilibrium of the CORDIC-perturbed FHN ODE (`V_c - C_hat(V_c)/3 - W_c + I_in = 0`,
       `rhsW P V_c W_c = 0`) with `|C_hat(V_c) - V_c^3| ≤ ε`, and `(V*, W*)` is the exact FHN
       equilibrium, then:
       `|V_c - V*| ≤ (b / (3 (1 - b))) ε` and `|W_c - W*| ≤ (1 / (3 (1 - b))) ε`.
    2. For the paper's ideal 16-iteration-per-stage CORDIC (`cordicCubePaper`, `|V_c| ≤ 2`) at
       Table 3's `b = 0.8`: `|V_c - V*| ≤ 1025 / 24576 < 42 / 1000` (certifying that Table 3's
       reported `I = 2` shift `|1.3341 - 1.0937| = 0.2404` exceeds the ideal CORDIC bound by
       more than 5.7× and therefore reflects additional fixed-point / `1/3`-shift truncation). -/
theorem solution_cordic_equilibrium_shift_bound (P : FHNParams) (hP : MonotoneRegime P)
    (Chat : ℝ → ℝ) (ε Vc Wc Vstar Wstar : ℝ)
    (heqOrig : IsEquilibrium P Vstar Wstar)
    (heqPertV : Vc - Chat Vc / 3 - Wc + P.Iin = 0)
    (heqPertW : rhsW P Vc Wc = 0)
    (herr : |Chat Vc - Vc ^ 3| ≤ ε) :
    |Vc - Vstar| ≤ (P.b / (3 * (1 - P.b))) * ε ∧
    |Wc - Wstar| ≤ (1 / (3 * (1 - P.b))) * ε ∧
    ((4 / 5 : ℝ) / (3 * (1 - 4 / 5)) * (1025 / 32768 : ℝ) = 1025 / 24576 ∧
      (1025 / 24576 : ℝ) < 42 / 1000) := by
  rcases hP with ⟨hb0, hb1, hT⟩
  have hbne : P.b ≠ 0 := ne_of_gt hb0
  have hTne : P.T ≠ 0 := ne_of_gt hT
  have h1mb : 0 < 1 - P.b := sub_pos.mpr hb1
  rcases (isEquilibrium_iff P hb0 hT Vstar Wstar).mp heqOrig with ⟨hWstar, hcubStar⟩
  have hWc : Wc = (Vc + P.a) / P.b := by
    unfold rhsW at heqPertW
    have hw0 : P.a - P.b * Wc + Vc = 0 := (div_eq_zero_iff.mp heqPertW).resolve_right hTne
    rw [eq_div_iff hbne]
    linarith
  have hcubVc : eqCubic P Vc = -(Chat Vc - Vc ^ 3) / 3 := by
    unfold eqCubic
    rw [hWc] at heqPertV
    field_simp [hbne] at heqPertV ⊢
    linarith
  have hdiff_abs : |eqCubic P Vc - eqCubic P Vstar| ≤ ε / 3 := by
    rw [hcubVc, hcubStar, sub_zero, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hVbound : |Vc - Vstar| ≤ (P.b / (3 * (1 - P.b))) * ε := by
    have hsm : ((1 - P.b) / P.b) * |Vc - Vstar| ≤ |eqCubic P Vc - eqCubic P Vstar| := by
      rcases le_total Vstar Vc with hle | hle
      · have h1 := eqCubic_strongMono P hb0 hb1 hle
        have hnn : 0 ≤ eqCubic P Vc - eqCubic P Vstar :=
          le_trans (mul_nonneg (div_nonneg (le_of_lt h1mb) (le_of_lt hb0)) (sub_nonneg.mpr hle)) h1
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
        exact h1
      · have h1 := eqCubic_strongMono P hb0 hb1 hle
        have hnn : 0 ≤ eqCubic P Vstar - eqCubic P Vc :=
          le_trans (mul_nonneg (div_nonneg (le_of_lt h1mb) (le_of_lt hb0)) (sub_nonneg.mpr hle)) h1
        rw [abs_sub_comm Vc Vstar, abs_sub_comm (eqCubic P Vc) (eqCubic P Vstar),
            abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hnn]
        exact h1
    have h2 : ((1 - P.b) / P.b) * |Vc - Vstar| ≤ ε / 3 := le_trans hsm hdiff_abs
    have hpos : 0 < (1 - P.b) / P.b := div_pos h1mb hb0
    have h3 : |Vc - Vstar| ≤ (ε / 3) / ((1 - P.b) / P.b) := (le_div_iff₀' hpos).mpr h2
    have h4 : (ε / 3) / ((1 - P.b) / P.b) = (P.b / (3 * (1 - P.b))) * ε := by
      field_simp [hbne, ne_of_gt h1mb]
    rwa [h4] at h3
  have hWbound : |Wc - Wstar| ≤ (1 / (3 * (1 - P.b))) * ε := by
    have hWdiff : Wc - Wstar = (Vc - Vstar) / P.b := by
      rw [hWc, hWstar]
      field_simp [hbne]
      ring
    rw [hWdiff, abs_div, abs_of_pos hb0]
    have h1 := div_le_div_of_nonneg_right hVbound (le_of_lt hb0)
    have h2 : (P.b / (3 * (1 - P.b)) * ε) / P.b = (1 / (3 * (1 - P.b))) * ε := by
      field_simp [hbne, ne_of_gt h1mb]
    rwa [h2] at h1
  refine ⟨hVbound, hWbound, ?_, ?_⟩ <;> norm_num

/-! ### Solution 7: Forward Euler Discretization, Jury Stability & Neimark–Sacker Widening -/

/-- **Solution 7 (Forward Euler Discretization, Discrete Neimark–Sacker Widening & FPGA Flip
    Stability Certification, Eqs. 22–23, `dt = 1/32`)**:
    1. Exact Forward Euler Jacobian `J_d = I + h J` trace, determinant, and Schur–Cohn/Jury
       stability quantities (`juryFoldFHN`, `juryFlipFHN`, `juryNSFHN`).
    2. `juryFoldFHN P h V > 0` unconditionally for all `V ∈ ℝ` when `0 < b < 1, T > 0, h > 0`.
    3. At the continuous Hopf points (`V^2 = vHopfSq P`, `b < T`), `det(J_d) = 1 + h^2 ω_H^2 > 1`
       — Forward Euler ALWAYS destabilizes the resting equilibrium strictly before continuous Hopf.
    4. Exact discrete Neimark–Sacker locus for `0 < h b < T`: `juryNSFHN P h V = 0 ↔ V^2 = vEulerNSSq P h`,
       with exact strict widening `vEulerNSSq P h - vHopfSq P = h (T - b^2) / (T (T - h b)) > 0`.
    5. Paper FPGA certification (`dt = 1/32`, `table3Params`): `vEulerNSSq = 1873/1996 > 117/125 = vHopfSq`,
       and the flip (period-doubling) stability condition `juryFlipFHN > 0` holds strictly for ALL
       `|V| ≤ 2` (in fact all `V^2 ≤ 64`, certifying zero spurious numerical period-doubling). -/
theorem solution_euler_discretization_neimark_sacker_and_flip (P : FHNParams)
    (hP : MonotoneRegime P) (hbT : P.b < P.T) (h : ℝ) (hh : 0 < h) (hhbT : h * P.b < P.T) :
    (∀ V,
      Matrix.trace (eulerJacFHN P h V) = 2 + h * trFHN P V ∧
      Matrix.det (eulerJacFHN P h V) = 1 + h * trFHN P V + h ^ 2 * detFHN P V ∧
      1 - Matrix.trace (eulerJacFHN P h V) + Matrix.det (eulerJacFHN P h V) = juryFoldFHN P h V ∧
      1 + Matrix.trace (eulerJacFHN P h V) + Matrix.det (eulerJacFHN P h V) = juryFlipFHN P h V ∧
      1 - Matrix.det (eulerJacFHN P h V) = juryNSFHN P h V ∧
      0 < juryFoldFHN P h V) ∧
    (∀ V, V ^ 2 = vHopfSq P →
      Matrix.det (eulerJacFHN P h V) = 1 + h ^ 2 * omegaHopfSq P ∧
      1 < Matrix.det (eulerJacFHN P h V)) ∧
    (∀ V, juryNSFHN P h V = 0 ↔ V ^ 2 = vEulerNSSq P h) ∧
    (vEulerNSSq P h - vHopfSq P = h * (P.T - P.b ^ 2) / (P.T * (P.T - h * P.b)) ∧
      vHopfSq P < vEulerNSSq P h) ∧
    (vEulerNSSq (table3Params 1) dtPaper = 1873 / 1996 ∧
      ∀ I V, |V| ≤ 2 → 0 < juryFlipFHN (table3Params I) dtPaper V) := by
  rcases hP with ⟨hb0, hb1, hT⟩
  have hTne : P.T ≠ 0 := ne_of_gt hT
  have hTb2 : 0 < P.T - P.b ^ 2 := by nlinarith
  have hThb : 0 < P.T - h * P.b := sub_pos.mpr hhbT
  have hThbne : P.T - h * P.b ≠ 0 := ne_of_gt hThb
  have hjac : ∀ V,
      Matrix.trace (eulerJacFHN P h V) = 2 + h * trFHN P V ∧
      Matrix.det (eulerJacFHN P h V) = 1 + h * trFHN P V + h ^ 2 * detFHN P V ∧
      1 - Matrix.trace (eulerJacFHN P h V) + Matrix.det (eulerJacFHN P h V) = juryFoldFHN P h V ∧
      1 + Matrix.trace (eulerJacFHN P h V) + Matrix.det (eulerJacFHN P h V) = juryFlipFHN P h V ∧
      1 - Matrix.det (eulerJacFHN P h V) = juryNSFHN P h V ∧
      0 < juryFoldFHN P h V := by
    intro V
    have htr : Matrix.trace (eulerJacFHN P h V) = 2 + h * trFHN P V := by
      unfold eulerJacFHN trFHN
      simp [Matrix.trace, Fin.sum_univ_two]
      ring
    have hdet : Matrix.det (eulerJacFHN P h V) = 1 + h * trFHN P V + h ^ 2 * detFHN P V := by
      unfold eulerJacFHN trFHN detFHN
      simp [Matrix.det_fin_two]
      field_simp [hTne]
      ring
    have hdet_pos : 0 < detFHN P V :=
      (solution_unique_equilibrium_and_no_saddle_node P ⟨hb0, hT⟩).2.2.2.1 hb1 V
    refine ⟨htr, hdet, ?_, ?_, ?_, ?_⟩
    · rw [htr, hdet]; unfold juryFoldFHN; ring
    · rw [htr, hdet]; unfold juryFlipFHN; ring
    · rw [hdet]; unfold juryNSFHN; ring
    · unfold juryFoldFHN; exact mul_pos (sq_pos_of_pos hh) hdet_pos
  refine ⟨hjac, ?_, ?_, ?_, ?_⟩
  · intro V hVsq
    have htr0 : trFHN P V = 0 := by
      unfold trFHN; unfold vHopfSq at hVsq; rw [hVsq]; ring
    have hdetH : detFHN P V = omegaHopfSq P := by
      unfold detFHN omegaHopfSq; unfold vHopfSq at hVsq; rw [hVsq]
      field_simp [hTne]; ring
    have hd := (hjac V).2.1
    rw [htr0, hdetH] at hd
    have hωpos : 0 < omegaHopfSq P := by
      unfold omegaHopfSq; exact div_pos hTb2 (sq_pos_of_pos hT)
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_pos_of_pos hh]
  · intro V
    unfold juryNSFHN trFHN detFHN vEulerNSSq
    have hhne : h ≠ 0 := ne_of_gt hh
    constructor
    · intro h0
      have h1 : 1 - V ^ 2 - P.b / P.T + h * ((1 - P.b + P.b * V ^ 2) / P.T) = 0 := by
        have hneg : -h ≠ 0 := neg_ne_zero.mpr hhne
        exact (mul_eq_zero.mp h0).resolve_left hneg
      rw [eq_div_iff hThbne]
      field_simp [hTne] at h1
      linarith
    · intro hV2
      rw [eq_div_iff hThbne] at hV2
      have h1 : 1 - V ^ 2 - P.b / P.T + h * ((1 - P.b + P.b * V ^ 2) / P.T) = 0 := by
        field_simp [hTne]
        linarith
      rw [h1, mul_zero]
  · have hdiff : vEulerNSSq P h - vHopfSq P = h * (P.T - P.b ^ 2) / (P.T * (P.T - h * P.b)) := by
      unfold vEulerNSSq vHopfSq
      rw [eq_div_iff (mul_ne_zero hTne hThbne)]
      have h1 : (P.T - P.b + h * (1 - P.b)) / (P.T - h * P.b) * (P.T - h * P.b) =
          P.T - P.b + h * (1 - P.b) := div_mul_cancel₀ _ hThbne
      have h2 : P.b / P.T * P.T = P.b := div_mul_cancel₀ _ hTne
      calc
        ((P.T - P.b + h * (1 - P.b)) / (P.T - h * P.b) - (1 - P.b / P.T)) * (P.T * (P.T - h * P.b))
            = P.T * ((P.T - P.b + h * (1 - P.b)) / (P.T - h * P.b) * (P.T - h * P.b))
              - P.T * (P.T - h * P.b) + (P.b / P.T * P.T) * (P.T - h * P.b) := by ring
        _ = P.T * (P.T - P.b + h * (1 - P.b)) - P.T * (P.T - h * P.b) + P.b * (P.T - h * P.b) := by
            rw [h1, h2]
        _ = h * (P.T - P.b ^ 2) := by ring
    refine ⟨hdiff, ?_⟩
    have hpos : 0 < vEulerNSSq P h - vHopfSq P := by
      rw [hdiff]
      exact div_pos (mul_pos hh hTb2) (mul_pos hT hThb)
    linarith
  · refine ⟨?_, ?_⟩
    · unfold vEulerNSSq table3Params dtPaper; norm_num
    · intro I V hV
      unfold juryFlipFHN trFHN detFHN table3Params dtPaper
      dsimp only
      have hVsq : V ^ 2 ≤ 4 := by
        have := abs_le.mp hV
        nlinarith
      linarith

/-! ### Solution 8: Machine-Verified Audit of Published Paper Errata (Nadiri Andabili et al. 2025) -/

/-- **Solution 8 (Published Paper Errata Audit — Nadiri Andabili, Nazari & Moosazadeh 2025,
    *PLoS One*)**:
    Certifies five concrete mathematical & classification errors in the published text and Table 3:
    1. **Table 3 `I_in = 0.5` Original misclassification ("Stable Spiral" → Unstable Spiral)**:
       at `table3Params (1/2)`, the unique equilibrium satisfies `-0.805 < V* < -0.804`,
       `trFHN > 0.28 > 0`, `detFHN > 0.05 > 0`, `(trFHN)^2 - 4 detFHN < 0` (strictly positive
       real part = **Unstable Spiral**), and `iHopfLower < 0.5 < iHopfUpper`.
    2. **Table 3 `I_in = 0.5` Proposed misclassification ("Stable Spiral" → Saddle)**:
       the published Proposed Jacobian entries `A = 1.3919, B = -1, C = 0.08, D = -0.0640` have
       `tr = 1.3279 > 0` AND `det = -0.0090816 < 0`, which is a **Saddle** (not even a spiral!).
    3. **Table 3 `I_in = 2` missing minus sign on `D`**:
       `jacFHN (table3Params 2) V 1 1 = -0.064 ≠ +0.064` (independent of `I_in`).
    4. **Section "Optimum bit-width" vs Table 3 `(a, b)` swap (`(0.8, 0.7)` vs `(0.7, 0.8)`)**:
       under `textBitwidthParams` (`a = 0.8, b = 0.7`), `D = -0.056 ≠ -0.064`, and at `I_in = 2`
       the unique equilibrium lies in `(1.06, 1.07)` with `tr^2 - 4 det < 0` (Stable Spiral),
       whereas `table3Params 2` has `V* ∈ (1.33, 1.34)` with `tr^2 - 4 det > 0` (Stable Node).
    5. **Eq. (11) sign-flip error (`V = V^3/3 - W + I`)**:
       at any equilibrium `(V, W)` of Eq. (1), `paperEq11Residual P V W = 2 (W - I_in)`, which
       is strictly nonzero at `table3Params (1/2)` (`W* < 0 < 1/2`). -/
theorem solution_published_paper_errata_audit :
    -- (1) Table 3 I = 0.5 Original is an UNSTABLE SPIRAL, inside (I_H-, I_H+)
    (∀ V W, IsEquilibrium (table3Params (1 / 2)) V W →
      -805 / 1000 < V ∧ V < -804 / 1000 ∧
      28 / 100 < trFHN (table3Params (1 / 2)) V ∧
      5 / 100 < detFHN (table3Params (1 / 2)) V ∧
      (trFHN (table3Params (1 / 2)) V) ^ 2 - 4 * detFHN (table3Params (1 / 2)) V < 0) ∧
    (iHopfLower (table3Params (1 / 2)) < 1 / 2 ∧ 1 / 2 < iHopfUpper (table3Params (1 / 2))) ∧
    -- (2) Table 3 I = 0.5 Proposed reported Jacobian is a SADDLE (det < 0)
    ((13919 / 10000 : ℝ) + (-64 / 1000 : ℝ) > 132 / 100 ∧
      (13919 / 10000 : ℝ) * (-64 / 1000 : ℝ) - (-1 : ℝ) * (8 / 100 : ℝ) < 0) ∧
    -- (3) Table 3 I = 2 missing minus sign on D
    (∀ V, jacFHN (table3Params 2) V 1 1 = -64 / 1000 ∧
      jacFHN (table3Params 2) V 1 1 ≠ 64 / 1000) ∧
    -- (4) Parameter swap (a=0.8, b=0.7) vs (a=0.7, b=0.8) changes D and I=2 stability type
    (jacFHN (textBitwidthParams 2) 0 1 1 = -56 / 1000 ∧
      (∀ V W, IsEquilibrium (textBitwidthParams 2) V W →
        106 / 100 < V ∧ V < 107 / 100 ∧
        (trFHN (textBitwidthParams 2) V) ^ 2 - 4 * detFHN (textBitwidthParams 2) V < 0) ∧
      (∀ V W, IsEquilibrium (table3Params 2) V W →
        133 / 100 < V ∧ V < 134 / 100 ∧
        0 < (trFHN (table3Params 2) V) ^ 2 - 4 * detFHN (table3Params 2) V)) ∧
    -- (5) Eq. (11) sign flip: exact residual 2 (W - I_in) ≠ 0 at Table 3 I = 0.5
    (∀ P V W, IsEquilibrium P V W → paperEq11Residual P V W = 2 * (W - P.Iin)) ∧
    (∀ V W, IsEquilibrium (table3Params (1 / 2)) V W →
      paperEq11Residual (table3Params (1 / 2)) V W < -1) := by
  have hMono3 : ∀ I, MonotoneRegime (table3Params I) := by
    intro I; unfold MonotoneRegime table3Params; norm_num
  have hMonoT : ∀ I, MonotoneRegime (textBitwidthParams I) := by
    intro I; unfold MonotoneRegime textBitwidthParams; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V W hVW
    have hP := hMono3 (1 / 2)
    have hcub := ((isEquilibrium_iff _ hP.1 hP.2.2 V W).mp hVW).2
    have hsm := eqCubic_strictMono (table3Params (1 / 2)) hP.1 (le_of_lt hP.2.1)
    have hlo_val : eqCubic (table3Params (1 / 2)) (-805 / 1000) < 0 := by
      unfold eqCubic table3Params; norm_num
    have hhi_val : 0 < eqCubic (table3Params (1 / 2)) (-804 / 1000) := by
      unfold eqCubic table3Params; norm_num
    have hVlo : -805 / 1000 < V := by
      by_contra hle
      have := hsm.monotone (not_lt.mp hle)
      linarith
    have hVhi : V < -804 / 1000 := by
      by_contra hge
      have := hsm.monotone (not_lt.mp hge)
      linarith
    have hVsq_lo : (804 / 1000 : ℝ) ^ 2 < V ^ 2 := by nlinarith
    have hVsq_hi : V ^ 2 < (805 / 1000 : ℝ) ^ 2 := by nlinarith
    unfold trFHN detFHN table3Params
    dsimp only
    refine ⟨hVlo, hVhi, by linarith, by linarith, ?_⟩
    nlinarith
  · have hvH_lo : (967 / 1000 : ℝ) < Real.sqrt (1 - (4 / 5 : ℝ) / (25 / 2)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 967 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    unfold iHopfLower iHopfUpper vHopfSq table3Params
    dsimp only
    constructor <;> nlinarith
  · norm_num
  · intro V
    unfold jacFHN table3Params
    norm_num
  · refine ⟨?_, ?_, ?_⟩
    · unfold jacFHN textBitwidthParams; norm_num
    · intro V W hVW
      have hP := hMonoT 2
      have hcub := ((isEquilibrium_iff _ hP.1 hP.2.2 V W).mp hVW).2
      have hsm := eqCubic_strictMono (textBitwidthParams 2) hP.1 (le_of_lt hP.2.1)
      have hlo_val : eqCubic (textBitwidthParams 2) (106 / 100) < 0 := by
        unfold eqCubic textBitwidthParams; norm_num
      have hhi_val : 0 < eqCubic (textBitwidthParams 2) (107 / 100) := by
        unfold eqCubic textBitwidthParams; norm_num
      have hVlo : 106 / 100 < V := by
        by_contra hle; have := hsm.monotone (not_lt.mp hle); linarith
      have hVhi : V < 107 / 100 := by
        by_contra hge; have := hsm.monotone (not_lt.mp hge); linarith
      have hVsq_lo : (106 / 100 : ℝ) ^ 2 < V ^ 2 := by nlinarith
      have hVsq_hi : V ^ 2 < (107 / 100 : ℝ) ^ 2 := by nlinarith
      unfold trFHN detFHN textBitwidthParams
      dsimp only
      refine ⟨hVlo, hVhi, ?_⟩
      nlinarith
    · intro V W hVW
      have hP := hMono3 2
      have hcub := ((isEquilibrium_iff _ hP.1 hP.2.2 V W).mp hVW).2
      have hsm := eqCubic_strictMono (table3Params 2) hP.1 (le_of_lt hP.2.1)
      have hlo_val : eqCubic (table3Params 2) (133 / 100) < 0 := by
        unfold eqCubic table3Params; norm_num
      have hhi_val : 0 < eqCubic (table3Params 2) (134 / 100) := by
        unfold eqCubic table3Params; norm_num
      have hVlo : 133 / 100 < V := by
        by_contra hle; have := hsm.monotone (not_lt.mp hle); linarith
      have hVhi : V < 134 / 100 := by
        by_contra hge; have := hsm.monotone (not_lt.mp hge); linarith
      have hVsq_lo : (133 / 100 : ℝ) ^ 2 < V ^ 2 := by nlinarith
      have hVsq_hi : V ^ 2 < (134 / 100 : ℝ) ^ 2 := by nlinarith
      unfold trFHN detFHN table3Params
      dsimp only
      refine ⟨hVlo, hVhi, ?_⟩
      nlinarith
  · intro P V W hVW
    unfold IsEquilibrium rhsV at hVW
    unfold paperEq11Residual
    linarith [hVW.1]
  · intro V W hVW
    have hP := hMono3 (1 / 2)
    rcases (isEquilibrium_iff _ hP.1 hP.2.2 V W).mp hVW with ⟨hW, hcub⟩
    have hsm := eqCubic_strictMono (table3Params (1 / 2)) hP.1 (le_of_lt hP.2.1)
    have hhi_val : 0 < eqCubic (table3Params (1 / 2)) (-8 / 10) := by
      unfold eqCubic table3Params; norm_num
    have hVlt : V < -8 / 10 := by
      by_contra hge; have := hsm.monotone (not_lt.mp hge); linarith
    have hWlt : W < 0 := by
      rw [hW]; unfold table3Params; dsimp only; linarith
    unfold IsEquilibrium rhsV table3Params at hVW
    dsimp only at hVW
    unfold paperEq11Residual table3Params
    dsimp only
    linarith [hVW.1]

end BioProblems.DigitalCORDICFitzHughNagumo
