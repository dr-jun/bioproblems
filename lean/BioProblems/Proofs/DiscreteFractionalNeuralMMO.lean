import BioProblems.Statements.DiscreteFractionalNeuralMMO
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Mixed-Mode Oscillations in the Discrete Fractional FitzHugh–Rinzel Model

Machine-verified Lean 4.33.1 + Mathlib proofs for the three-timescale slow–fast FitzHugh–Rinzel
(FH-R) neuron model and its Caputo discrete fractional-order formulations from Rashid, Ali,
Sultana, Zia & Elagan (2024), *Heliyon* 10:e40659 (`DOI:10.1016/j.heliyon.2024.e40659`,
`PMC11636111`), Eqs. (2.1)–(2.8), (3.1)–(3.11), and (4.1)–(4.8).
-/

namespace BioProblems.DiscreteFractionalNeuralMMO

noncomputable section

/-! ### Private helper lemmas for Caputo weights, integrating factors, cubics, and trig bounds -/

private lemma caputoWeight_pos {χ : ℝ} (hχ : 0 < χ) : ∀ k : ℕ, 0 < caputoWeight χ k
  | 0 => by simp [caputoWeight]
  | k + 1 => by
      simp only [caputoWeight]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum : 0 < (k : ℝ) + χ := by linarith only [hk, hχ]
      have hden : 0 < (k : ℝ) + 1 := by linarith only [hk]
      exact mul_pos (div_pos hnum hden) (caputoWeight_pos hχ k)

private lemma caputoWeight_eq_gamma {χ : ℝ} (hχ : 0 < χ) :
    ∀ k : ℕ, caputoWeight χ k =
      Real.Gamma ((k : ℝ) + χ) / (Real.Gamma χ * Real.Gamma ((k : ℝ) + 1))
  | 0 => by
      simp only [caputoWeight, Nat.cast_zero, zero_add, Real.Gamma_one, mul_one]
      have hG : Real.Gamma χ ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hχ)
      exact (div_self hG).symm
  | k + 1 => by
      rw [caputoWeight, caputoWeight_eq_gamma hχ k]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hkχ : (k : ℝ) + χ ≠ 0 := by linarith only [hk, hχ]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by linarith only [hk]
      have hGχ : Real.Gamma χ ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hχ)
      have hGk1 : Real.Gamma ((k : ℝ) + 1) ≠ 0 :=
        ne_of_gt (Real.Gamma_pos_of_pos (by linarith only [hk]))
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hGnum : Real.Gamma ((k : ℝ) + 1 + χ) = ((k : ℝ) + χ) * Real.Gamma ((k : ℝ) + χ) := by
        have heq : (k : ℝ) + 1 + χ = ((k : ℝ) + χ) + 1 := by ring
        rw [heq, Real.Gamma_add_one hkχ]
      have hGden : Real.Gamma ((k : ℝ) + 1 + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
        Real.Gamma_add_one hk1
      rw [hGnum, hGden]
      field_simp [hk1, hGχ, hGk1]

private lemma caputoWeight_one : ∀ k : ℕ, caputoWeight 1 k = 1
  | 0 => rfl
  | k + 1 => by
      rw [caputoWeight, caputoWeight_one k]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [div_self hne, one_mul]

private lemma caputoWeight_sum {χ : ℝ} (hχ : 0 < χ) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, caputoWeight χ j = ((n : ℝ) / χ) * caputoWeight χ n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, caputoWeight_sum hχ n, caputoWeight]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hχne : χ ≠ 0 := ne_of_gt hχ
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hχne, hn1]

private lemma caputoWeight_le_one {χ : ℝ} (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) :
    ∀ k : ℕ, caputoWeight χ k ≤ 1
  | 0 => by simp [caputoWeight]
  | k + 1 => by
      rw [caputoWeight]
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hden : 0 < (k : ℝ) + 1 := by linarith only [hk]
      have hfrac : ((k : ℝ) + χ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hden]
        linarith only [hχ1]
      have hpos : 0 < caputoWeight χ k := caputoWeight_pos hχ0 k
      have hle := caputoWeight_le_one hχ0 hχ1 k
      nlinarith only [hfrac, hpos, hle]

private lemma exp_upper_bound_lyap {V : ℝ → ℝ} {α C : ℝ} (hα : 0 < α)
    (hdiff : ∀ t ≥ 0, ∃ d, HasDerivAt V d t ∧ d ≤ -α * V t + C) :
    ∀ t ≥ 0, V t ≤ C / α + (V 0 - C / α) * Real.exp (-α * t) := by
  let g : ℝ → ℝ := fun t => Real.exp (α * t) * (C / α - V t)
  have hαne : α ≠ 0 := ne_of_gt hα
  have hg_deriv : ∀ t ≥ 0, ∃ dg, HasDerivAt g dg t ∧ 0 ≤ dg := by
    intro t ht
    rcases hdiff t ht with ⟨d, hdV, hd_le⟩
    have he : HasDerivAt (fun s : ℝ => Real.exp (α * s)) (Real.exp (α * t) * α) t := by
      have hlin : HasDerivAt (fun s : ℝ => α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      exact hlin.exp
    have hsub : HasDerivAt (fun s : ℝ => C / α - V s) (-d) t := by
      refine ((hasDerivAt_const t (C / α)).sub hdV).congr_deriv ?_
      ring
    refine ⟨Real.exp (α * t) * α * (C / α - V t) + Real.exp (α * t) * (-d), he.mul hsub, ?_⟩
    have hexp : 0 < Real.exp (α * t) := Real.exp_pos _
    have hfac : Real.exp (α * t) * α * (C / α - V t) + Real.exp (α * t) * (-d) =
        Real.exp (α * t) * ((-α * V t + C) - d) := by
      field_simp [hαne]
      ring
    rw [hfac]
    exact mul_nonneg (le_of_lt hexp) (by linarith only [hd_le])
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      rcases hg_deriv t ht with ⟨_, hdg, _⟩
      exact hdg.continuousAt.continuousWithinAt
    · intro t ht
      rcases hg_deriv t (interior_subset ht) with ⟨_, hdg, _⟩
      exact hdg.differentiableAt.differentiableWithinAt
    · intro t ht
      rcases hg_deriv t (interior_subset ht) with ⟨dg, hdg, hdg0⟩
      rw [hdg.deriv]
      exact hdg0
  intro t ht
  have hle : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = C / α - V 0 := by simp [g]
  have hgt : g t = Real.exp (α * t) * (C / α - V t) := rfl
  rw [hg0, hgt] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-α * t)))
  have hcancel : Real.exp (-α * t) * (Real.exp (α * t) * (C / α - V t)) = C / α - V t := by
    rw [← mul_assoc, ← Real.exp_add]
    have hsum : -α * t + α * t = 0 := by ring
    rw [hsum, Real.exp_zero, one_mul]
  rw [hcancel] at hmul
  linarith only [hmul]

private lemma sin_ge_sub_cube {x : ℝ} (hx0 : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - t + t ^ 3 / 6
  let g' : ℝ → ℝ := fun t => Real.cos t - 1 + t ^ 2 / 2
  have hg' : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      have hp := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      refine hp.congr_deriv ?_
      ring
    exact h1.add h2
  have hg'' : ∀ t : ℝ, HasDerivAt g' (t - Real.sin t) t := by
    intro t
    have h1 := (Real.hasDerivAt_cos t).sub (hasDerivAt_const t (1 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have hp := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      ring
    refine (h1.add h2).congr_deriv ?_
    ring
  have hsin_le_id : ∀ t ≥ 0, Real.sin t ≤ t := by
    let h : ℝ → ℝ := fun s => s - Real.sin s
    have hh : ∀ s : ℝ, HasDerivAt h (1 - Real.cos s) s :=
      fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_sin s)
    have hmono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hh s).continuousAt.continuousWithinAt)
        (fun s _ => (hh s).differentiableAt.differentiableWithinAt)
        (fun s _ => ?_)
      rw [(hh s).deriv]
      linarith only [Real.cos_le_one s]
    intro t ht
    have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [h, Real.sin_zero, sub_zero] at hle
    linarith only [hle]
  have hg'_nonneg : ∀ t ≥ 0, 0 ≤ g' t := by
    have hmono : MonotoneOn g' (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hg'' s).continuousAt.continuousWithinAt)
        (fun s _ => (hg'' s).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_)
      rw [(hg'' s).deriv]
      linarith only [hsin_le_id s (interior_subset hs)]
    intro t ht
    have hle := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
    simp only [g', Real.cos_zero] at hle
    norm_num at hle
    exact hle
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (hg' s).continuousAt.continuousWithinAt)
      (fun s _ => (hg' s).differentiableAt.differentiableWithinAt)
      (fun s hs => ?_)
    rw [(hg' s).deriv]
    exact hg'_nonneg s (interior_subset hs)
  have hle := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx0) hx0
  simp only [g, Real.sin_zero] at hle
  norm_num at hle
  linarith only [hle]

/-! ### Solution Theorem 1: Caputo Kernel, Volterra Equivalence & Eq. (3.9)/(3.11) Gamma-Pole Audit -/

/-- **Theorem 1 (Discrete Caputo Fractional Kernel Properties & Published Eq. (3.9)/(3.11) Erratum)**:
    1. Exact Gamma representation `w_χ(k) = Γ(k + χ) / (Γ(χ) Γ(k + 1))` for all `χ > 0, k ∈ ℕ`;
    2. Strict positivity, unit upper bound `0 < w_χ(k) ≤ 1`, and monotonicity `w_χ(k+1) ≤ w_χ(k)`
       (strictly decreasing for `0 < χ < 1`);
    3. Exact hockey-stick cumulative sum identity `∑_{j=0}^{n-1} w_χ(j) = (n / χ) w_χ(n)`;
    4. Exact integer-order Euler recovery at `χ = 1`: `w_1(k) = 1` and the Volterra scheme
       (Eq. 2.6) is equivalent to the classical forward difference `u(n+1) = u(n) + G(u(n))`;
    5. Exact constant-equilibrium invariance (Remark 2.2) for all incommensurate orders
       `(χ_1, χ_2, χ_3) ∈ ℝ^3`;
    6. **Published Eq. (3.9)/(3.11) Index-Shift & Gamma-Pole Erratum**: at the final index
       `ν = ψ`, the published kernel `Γ(ψ - ν - 1 + χ) / (Γ(χ) Γ(ψ - ν))` evaluates `Γ(0)` in
       the denominator (a classical Gamma pole, giving `0` in Mathlib rather than `w_χ(0) = 1`). -/
theorem solution_caputo_kernel_gamma_and_volterra_properties :
    (∀ {χ : ℝ}, 0 < χ → ∀ k : ℕ,
      caputoWeight χ k = Real.Gamma ((k : ℝ) + χ) / (Real.Gamma χ * Real.Gamma ((k : ℝ) + 1))) ∧
    (∀ {χ : ℝ}, 0 < χ → χ ≤ 1 → ∀ k : ℕ,
      0 < caputoWeight χ k ∧ caputoWeight χ (k + 1) ≤ caputoWeight χ k ∧ caputoWeight χ k ≤ 1) ∧
    (∀ {χ : ℝ}, 0 < χ → ∀ n : ℕ,
      ∑ j ∈ Finset.range n, caputoWeight χ j = ((n : ℝ) / χ) * caputoWeight χ n) ∧
    (∀ (G : ℝ → ℝ) (u : ℕ → ℝ),
      IsCaputoVolterraSol 1 G u ↔ ∀ n : ℕ, u (n + 1) = u n + G (u n)) ∧
    (∀ (P : FHRParams) (χ1 χ2 χ3 u1s u2s u3s : ℝ),
      IsFHREquilibrium P u1s u2s u3s →
      IsIncommFHRSol P χ1 χ2 χ3 (fun _ => u1s) (fun _ => u2s) (fun _ => u3s)) ∧
    (∀ (χ : ℝ) (psi : ℕ), publishedVolterraKernel χ psi psi = 0 ∧ caputoWeight χ 0 = 1) := by
  refine ⟨fun hχ k => caputoWeight_eq_gamma hχ k, ?_, fun hχ n => caputoWeight_sum hχ n,
    ?_, ?_, ?_⟩
  · intro χ hχ0 hχ1 k
    have hpos := caputoWeight_pos hχ0 k
    have hle1 := caputoWeight_le_one hχ0 hχ1 k
    refine ⟨hpos, ?_, hle1⟩
    rw [caputoWeight]
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hden : 0 < (k : ℝ) + 1 := by linarith only [hk]
    have hfrac : ((k : ℝ) + χ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hden]; linarith only [hχ1]
    nlinarith only [hfrac, hpos]
  · intro G u
    constructor
    · intro hvol n
      have hn := hvol n
      have hn1 := hvol (n + 1)
      simp_rw [caputoWeight_one, one_mul] at hn hn1
      rw [hn1, Finset.sum_range_succ, ← add_assoc, ← hn]
    · intro hstep n
      induction n with
      | zero => simp
      | succ k ih =>
          rw [hstep k]
          nth_rw 1 [ih]
          simp_rw [caputoWeight_one, one_mul]
          rw [Finset.sum_range_succ, add_assoc]
  · intro P χ1 χ2 χ3 u1s u2s u3s ⟨h1, h2, h3⟩
    exact ⟨fun n => by simp [h1], fun n => by simp [h2], fun n => by simp [h3]⟩
  · intro χ psi
    refine ⟨?_, rfl⟩
    unfold publishedVolterraKernel
    rw [sub_self, Real.Gamma_zero, mul_zero, div_zero]

/-! ### Solution Theorem 2: Global Continuous-Time Lyapunov Dissipativity & Absorbing Ellipsoid -/

/-- **Theorem 2 (Exact Cross-Term Cancellation & Global Compact Absorbing Ellipsoid for Eq. 3.1)**:
    Along every differentiable trajectory `(u_1, u_2, u_3)` solving the continuous 3D FH-R ODE
    (Eq. 3.1) with `ValidFHRParams P`:
    1. All inter-variable coupling terms (`-u_1 u_2 + u_2 u_1` and `+u_1 u_3 - u_3 u_1`) cancel
       identically in `d/dt V(u_1, u_2, u_3)`;
    2. With `α = min(1, ρ ς_2, μ ς_4) > 0` and
       `C = 3 + ℑ^2 / 2 + ς_1^2 / (2 ς_2) + ς_3^2 / (2 ς_4) > 0`,
       `V'(t) ≤ -α V(t) + C` holds for all `t ≥ 0`;
    3. Hence every trajectory satisfies the global exponential absorbing envelope
       `V(t) ≤ C / α + (V(0) - C / α) e^{-α t}` and the compact ellipsoid `{V ≤ C / α}` is
       positively invariant. -/
theorem solution_continuous_lyapunov_dissipativity
    {P : FHRParams} (hP : ValidFHRParams P)
    {u1 u2 u3 : ℝ → ℝ}
    (hsol : ∀ t ≥ 0,
      HasDerivAt u1 (fhrRHS1 P (u1 t) (u2 t) (u3 t)) t ∧
      HasDerivAt u2 (fhrRHS2 P (u1 t) (u2 t)) t ∧
      HasDerivAt u3 (fhrRHS3 P (u1 t) (u3 t)) t) :
    let α := min 1 (min (P.rho * P.s2) (P.mu * P.s4))
    let C := 3 + P.I_ext ^ 2 / 2 + P.s1 ^ 2 / (2 * P.s2) + P.s3 ^ 2 / (2 * P.s4)
    0 < α ∧ 0 < C ∧
    (∀ t ≥ 0, HasDerivAt (fun s => lyapEnergy P (u1 s) (u2 s) (u3 s))
      (u1 t ^ 2 - u1 t ^ 4 / 3 + P.I_ext * u1 t - P.s2 * u2 t ^ 2 + P.s1 * u2 t -
        P.s4 * u3 t ^ 2 + P.s3 * u3 t) t) ∧
    (∀ t ≥ 0, lyapEnergy P (u1 t) (u2 t) (u3 t) ≤
      C / α + (lyapEnergy P (u1 0) (u2 0) (u3 0) - C / α) * Real.exp (-α * t)) ∧
    (lyapEnergy P (u1 0) (u2 0) (u3 0) ≤ C / α →
      ∀ t ≥ 0, lyapEnergy P (u1 t) (u2 t) (u3 t) ≤ C / α) := by
  intro α C
  rcases hP with ⟨hs2, hs4, hrho, hmu⟩
  have hα_pos : 0 < α := lt_min zero_lt_one (lt_min (mul_pos hrho hs2) (mul_pos hmu hs4))
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ P.I_ext ^ 2 / 2 := by positivity
    have h2 : 0 ≤ P.s1 ^ 2 / (2 * P.s2) := by positivity
    have h3 : 0 ≤ P.s3 ^ 2 / (2 * P.s4) := by positivity
    dsimp only [C]
    linarith only [h1, h2, h3]
  have hderiv : ∀ t ≥ 0, HasDerivAt (fun s => lyapEnergy P (u1 s) (u2 s) (u3 s))
      (u1 t ^ 2 - u1 t ^ 4 / 3 + P.I_ext * u1 t - P.s2 * u2 t ^ 2 + P.s1 * u2 t -
        P.s4 * u3 t ^ 2 + P.s3 * u3 t) t := by
    intro t ht
    rcases hsol t ht with ⟨h1, h2, h3⟩
    have hd1 : HasDerivAt (fun s => u1 s ^ 2 / 2)
        (u1 t * fhrRHS1 P (u1 t) (u2 t) (u3 t)) t := by
      have hp := (h1.pow 2).div_const (2 : ℝ)
      refine hp.congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun s => u2 s ^ 2 / (2 * P.rho))
        (u2 t * (P.s1 + u1 t - P.s2 * u2 t)) t := by
      have hp := (h2.pow 2).div_const (2 * P.rho)
      refine hp.congr_deriv ?_
      unfold fhrRHS2
      have hne : P.rho ≠ 0 := ne_of_gt hrho
      field_simp [hne]
      ring
    have hd3 : HasDerivAt (fun s => u3 s ^ 2 / (2 * P.mu))
        (u3 t * (P.s3 - u1 t - P.s4 * u3 t)) t := by
      have hp := (h3.pow 2).div_const (2 * P.mu)
      refine hp.congr_deriv ?_
      unfold fhrRHS3
      have hne : P.mu ≠ 0 := ne_of_gt hmu
      field_simp [hne]
      ring
    have hsum := (hd1.add hd2).add hd3
    refine hsum.congr_deriv ?_
    unfold fhrRHS1
    ring
  have hdiss : ∀ t ≥ 0,
      u1 t ^ 2 - u1 t ^ 4 / 3 + P.I_ext * u1 t - P.s2 * u2 t ^ 2 + P.s1 * u2 t -
        P.s4 * u3 t ^ 2 + P.s3 * u3 t ≤ -α * lyapEnergy P (u1 t) (u2 t) (u3 t) + C := by
    intro t _
    have hα1 : α ≤ 1 := min_le_left _ _
    have hα2 : α ≤ P.rho * P.s2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hα3 : α ≤ P.mu * P.s4 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hb1 : u1 t ^ 2 - u1 t ^ 4 / 3 + P.I_ext * u1 t + α * (u1 t ^ 2 / 2) ≤
        3 + P.I_ext ^ 2 / 2 := by
      have hsq1 : 0 ≤ (u1 t ^ 2 - 3) ^ 2 / 3 := by positivity
      have hsq2 : 0 ≤ (u1 t - P.I_ext) ^ 2 / 2 := by positivity
      have hu1_le : α * (u1 t ^ 2 / 2) ≤ u1 t ^ 2 / 2 :=
        mul_le_of_le_one_left (by positivity) hα1
      linarith only [hsq1, hsq2, hu1_le]
    have hb2 : -P.s2 * u2 t ^ 2 + P.s1 * u2 t + α * (u2 t ^ 2 / (2 * P.rho)) ≤
        P.s1 ^ 2 / (2 * P.s2) := by
      have hu2_le : α * (u2 t ^ 2 / (2 * P.rho)) ≤ (P.s2 / 2) * u2 t ^ 2 := by
        have h1 : α * (u2 t ^ 2 / (2 * P.rho)) ≤ (P.rho * P.s2) * (u2 t ^ 2 / (2 * P.rho)) :=
          mul_le_mul_of_nonneg_right hα2 (by positivity)
        have h2 : (P.rho * P.s2) * (u2 t ^ 2 / (2 * P.rho)) = (P.s2 / 2) * u2 t ^ 2 := by
          have hne : P.rho ≠ 0 := ne_of_gt hrho
          field_simp [hne]
        linarith only [h1, h2]
      have hsq : 0 ≤ (P.s2 * u2 t - P.s1) ^ 2 / (2 * P.s2) := by positivity
      have hexp : (P.s2 * u2 t - P.s1) ^ 2 / (2 * P.s2) =
          (P.s2 / 2) * u2 t ^ 2 - P.s1 * u2 t + P.s1 ^ 2 / (2 * P.s2) := by
        have hne : P.s2 ≠ 0 := ne_of_gt hs2
        field_simp [hne]
        ring
      linarith only [hu2_le, hsq, hexp]
    have hb3 : -P.s4 * u3 t ^ 2 + P.s3 * u3 t + α * (u3 t ^ 2 / (2 * P.mu)) ≤
        P.s3 ^ 2 / (2 * P.s4) := by
      have hu3_le : α * (u3 t ^ 2 / (2 * P.mu)) ≤ (P.s4 / 2) * u3 t ^ 2 := by
        have h1 : α * (u3 t ^ 2 / (2 * P.mu)) ≤ (P.mu * P.s4) * (u3 t ^ 2 / (2 * P.mu)) :=
          mul_le_mul_of_nonneg_right hα3 (by positivity)
        have h2 : (P.mu * P.s4) * (u3 t ^ 2 / (2 * P.mu)) = (P.s4 / 2) * u3 t ^ 2 := by
          have hne : P.mu ≠ 0 := ne_of_gt hmu
          field_simp [hne]
        linarith only [h1, h2]
      have hsq : 0 ≤ (P.s4 * u3 t - P.s3) ^ 2 / (2 * P.s4) := by positivity
      have hexp : (P.s4 * u3 t - P.s3) ^ 2 / (2 * P.s4) =
          (P.s4 / 2) * u3 t ^ 2 - P.s3 * u3 t + P.s3 ^ 2 / (2 * P.s4) := by
        have hne : P.s4 ≠ 0 := ne_of_gt hs4
        field_simp [hne]
        ring
      linarith only [hu3_le, hsq, hexp]
    unfold lyapEnergy
    dsimp only [C]
    linarith only [hb1, hb2, hb3]
  have henv : ∀ t ≥ 0, lyapEnergy P (u1 t) (u2 t) (u3 t) ≤
      C / α + (lyapEnergy P (u1 0) (u2 0) (u3 0) - C / α) * Real.exp (-α * t) :=
    exp_upper_bound_lyap hα_pos fun t ht => ⟨_, hderiv t ht, hdiss t ht⟩
  refine ⟨hα_pos, hC_pos, hderiv, henv, ?_⟩
  intro h0 t ht
  have he := henv t ht
  have hexp : 0 < Real.exp (-α * t) := Real.exp_pos _
  nlinarith only [he, h0, hexp]

/-! ### Solution Theorem 3: Exact Fast-Layer Bistability Criterion (`|u_2 - u_3 - ℑ| < 2/3`) -/

/-- **Theorem 3 (Exact Fast-Layer Critical-Manifold Decomposition & Bistability Criterion)**:
    For the fast subsystem `F(u_1; d) = u_1 - u_1^3 / 3 - d` with slow drive `d = u_2 - u_3 - ℑ`
    (Abstract & Eqs. 4.1, 4.4):
    1. Exact hyperbolic partition of `Ψ_0`: attracting outer branches `fastDeriv u_1 < 0 ↔ |u_1| > 1`,
       repelling middle branch `fastDeriv u_1 > 0 ↔ |u_1| < 1`, and non-degenerate folds at
       `u_1 = ±1` (`fastDeriv = 0`, second derivative `∓2 ≠ 0`);
    2. **Bistability (`|d| < 2/3`)**: there exist unique roots `u_- ∈ (-2, -1)`, `u_0 ∈ (-1, 1)`,
       and `u_+ ∈ (1, 2)` of `fastCubic · d = 0`, of which `u_-, u_+` are strictly stable
       (`fastDeriv < 0`) and `u_0` is strictly unstable (`fastDeriv > 0`);
    3. **Monostability (`|d| > 2/3`)**: `fastCubic · d = 0` has a unique real root (lying in
       `(-∞, -1)` for `d > 2/3` and in `(1, ∞)` for `d < -2/3`). -/
theorem solution_fast_layer_bistability_criterion :
    (∀ u1 : ℝ,
      (fastDeriv u1 < 0 ↔ 1 < |u1|) ∧
      (0 < fastDeriv u1 ↔ |u1| < 1) ∧
      (fastDeriv u1 = 0 ↔ u1 = 1 ∨ u1 = -1) ∧
      HasDerivAt fastDeriv (-2 * u1) u1) ∧
    (∀ d : ℝ, |d| < 2 / 3 →
      (∃! u : ℝ, u < -1 ∧ fastCubic u d = 0) ∧
      (∃! u : ℝ, -1 < u ∧ u < 1 ∧ fastCubic u d = 0) ∧
      (∃! u : ℝ, 1 < u ∧ fastCubic u d = 0)) ∧
    (∀ d : ℝ, 2 / 3 < |d| → ∃! u : ℝ, fastCubic u d = 0) := by
  have hcont : ∀ d : ℝ, Continuous (fun u => fastCubic u d) := fun d => by
    unfold fastCubic; fun_prop
  have hdiff_id : ∀ a b d : ℝ,
      fastCubic b d - fastCubic a d = (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 3) := by
    intro a b d; unfold fastCubic; ring
  have huniq_lo : ∀ d u v : ℝ, u < -1 → v < -1 → fastCubic u d = 0 → fastCubic v d = 0 → u = v := by
    intro d u v hu hv hfu hfv
    by_contra hne
    have h0 := hdiff_id u v d
    rw [hfu, hfv, sub_self] at h0
    have hfac : 1 - (u ^ 2 + u * v + v ^ 2) / 3 < 0 := by nlinarith only [hu, hv]
    rcases mul_eq_zero.mp h0.symm with hsub | h2
    · exact hne (by linarith only [hsub])
    · linarith only [hfac, h2]
  have huniq_mid : ∀ d u v : ℝ, -1 < u → u < 1 → -1 < v → v < 1 →
      fastCubic u d = 0 → fastCubic v d = 0 → u = v := by
    intro d u v hu1 hu2 hv1 hv2 hfu hfv
    by_contra hne
    have h0 := hdiff_id u v d
    rw [hfu, hfv, sub_self] at h0
    have hfac : 0 < 1 - (u ^ 2 + u * v + v ^ 2) / 3 := by
      have h1 : u ^ 2 < 1 := by nlinarith only [hu1, hu2]
      have h2 : v ^ 2 < 1 := by nlinarith only [hv1, hv2]
      have h3 : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith only [sq_nonneg (u - v)]
      linarith only [h1, h2, h3]
    rcases mul_eq_zero.mp h0.symm with hsub | h2
    · exact hne (by linarith only [hsub])
    · linarith only [hfac, h2]
  have huniq_hi : ∀ d u v : ℝ, 1 < u → 1 < v → fastCubic u d = 0 → fastCubic v d = 0 → u = v := by
    intro d u v hu hv hfu hfv
    by_contra hne
    have h0 := hdiff_id u v d
    rw [hfu, hfv, sub_self] at h0
    have hfac : 1 - (u ^ 2 + u * v + v ^ 2) / 3 < 0 := by nlinarith only [hu, hv]
    rcases mul_eq_zero.mp h0.symm with hsub | h2
    · exact hne (by linarith only [hsub])
    · linarith only [hfac, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro u1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold fastDeriv
      constructor
      · intro h; rw [lt_abs]; by_contra hnot; push Not at hnot; nlinarith only [h, hnot.1, hnot.2]
      · intro h; rcases lt_abs.mp h with h1 | h2
        · nlinarith only [h1]
        · nlinarith only [h2]
    · unfold fastDeriv
      constructor
      · intro h; rw [abs_lt]; constructor <;> nlinarith only [h]
      · intro h; rcases abs_lt.mp h with ⟨h1, h2⟩; nlinarith only [h1, h2]
    · unfold fastDeriv
      constructor
      · intro h
        have hfac : (u1 - 1) * (u1 + 1) = 0 := by linarith only [h]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; linarith only [h1]
        · right; linarith only [h2]
      · rintro (rfl | rfl) <;> norm_num
    · unfold fastDeriv
      refine ((hasDerivAt_const u1 (1 : ℝ)).sub (hasDerivAt_pow 2 u1)).congr_deriv ?_
      ring
  · intro d hd
    rcases abs_lt.mp hd with ⟨hd_lo, hd_hi⟩
    refine ⟨?_, ?_, ?_⟩
    · have hf_m2 : 0 < fastCubic (-2) d := by unfold fastCubic; linarith only [hd_hi]
      have hf_m1 : fastCubic (-1) d < 0 := by unfold fastCubic; linarith only [hd_lo]
      have hivt : (0 : ℝ) ∈ Set.Icc (fastCubic (-1) d) (fastCubic (-2) d) :=
        ⟨le_of_lt hf_m1, le_of_lt hf_m2⟩
      rcases intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ -1)
        (hcont d).continuousOn hivt with ⟨u, ⟨_, hu_le⟩, hfu⟩
      have hu_lt : u < -1 := lt_of_le_of_ne hu_le fun heq => by rw [heq] at hfu; linarith only [hfu, hf_m1]
      exact ⟨u, ⟨hu_lt, hfu⟩, fun v ⟨hv, hfv⟩ => huniq_lo d v u hv hu_lt hfv hfu⟩
    · have hf_m1 : fastCubic (-1) d < 0 := by unfold fastCubic; linarith only [hd_lo]
      have hf_p1 : 0 < fastCubic 1 d := by unfold fastCubic; linarith only [hd_hi]
      have hivt : (0 : ℝ) ∈ Set.Icc (fastCubic (-1) d) (fastCubic 1 d) :=
        ⟨le_of_lt hf_m1, le_of_lt hf_p1⟩
      rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (hcont d).continuousOn hivt with ⟨u, ⟨hu_ge, hu_le⟩, hfu⟩
      have hu1 : -1 < u := lt_of_le_of_ne hu_ge fun heq => by rw [← heq] at hfu; linarith only [hfu, hf_m1]
      have hu2 : u < 1 := lt_of_le_of_ne hu_le fun heq => by rw [heq] at hfu; linarith only [hfu, hf_p1]
      exact ⟨u, ⟨hu1, hu2, hfu⟩, fun v ⟨hv1, hv2, hfv⟩ => huniq_mid d v u hv1 hv2 hu1 hu2 hfv hfu⟩
    · have hf_p1 : 0 < fastCubic 1 d := by unfold fastCubic; linarith only [hd_hi]
      have hf_p2 : fastCubic 2 d < 0 := by unfold fastCubic; linarith only [hd_lo]
      have hivt : (0 : ℝ) ∈ Set.Icc (fastCubic 2 d) (fastCubic 1 d) :=
        ⟨le_of_lt hf_p2, le_of_lt hf_p1⟩
      rcases intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2)
        (hcont d).continuousOn hivt with ⟨u, ⟨hu_ge, _⟩, hfu⟩
      have hu_gt : 1 < u := lt_of_le_of_ne hu_ge fun heq => by rw [← heq] at hfu; linarith only [hfu, hf_p1]
      exact ⟨u, ⟨hu_gt, hfu⟩, fun v ⟨hv, hfv⟩ => huniq_hi d v u hv hu_gt hfv hfu⟩
  · intro d hd
    rcases lt_abs.mp hd with hd_pos | hd_neg
    · -- d > 2/3: unique root lies strictly in (-∞, -1)
      have hroot_lt : ∀ u, fastCubic u d = 0 → u < -1 := by
        intro u hfu
        by_contra hge
        have hge' : -1 ≤ u := le_of_not_gt hge
        have hfac : 2 / 3 - (u - u ^ 3 / 3) = (u - 1) ^ 2 * (u + 2) / 3 := by ring
        have hnonneg : 0 ≤ (u - 1) ^ 2 * (u + 2) / 3 := by
          have h1 : 0 ≤ (u - 1) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ u + 2 := by linarith only [hge']
          positivity
        unfold fastCubic at hfu
        linarith only [hfu, hfac, hnonneg, hd_pos]
      let a : ℝ := -(2 + 3 * d)
      have ha_lt : a ≤ -1 := by linarith only [hd_pos]
      have hf_a : 0 < fastCubic a d := by
        have hval : fastCubic a d = 9 * d ^ 3 + 18 * d ^ 2 + 8 * d + 2 / 3 := by
          unfold fastCubic; simp only [a]; ring
        rw [hval]
        have hd0 : 0 < d := by linarith only [hd_pos]
        positivity
      have hf_m1 : fastCubic (-1) d < 0 := by unfold fastCubic; linarith only [hd_pos]
      rcases intermediate_value_Icc' ha_lt (hcont d).continuousOn
        ⟨le_of_lt hf_m1, le_of_lt hf_a⟩ with ⟨u, _, hfu⟩
      exact ⟨u, hfu, fun v hfv => huniq_lo d v u (hroot_lt v hfv) (hroot_lt u hfu) hfv hfu⟩
    · -- d < -2/3: unique root lies strictly in (1, ∞)
      have hd_neg' : d < -2 / 3 := by linarith only [hd_neg]
      have hroot_gt : ∀ u, fastCubic u d = 0 → 1 < u := by
        intro u hfu
        by_contra hle
        have hle' : u ≤ 1 := le_of_not_gt hle
        have hfac : (u - u ^ 3 / 3) + 2 / 3 = (u + 1) ^ 2 * (2 - u) / 3 := by ring
        have hnonneg : 0 ≤ (u + 1) ^ 2 * (2 - u) / 3 := by
          have h1 : 0 ≤ (u + 1) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ 2 - u := by linarith only [hle']
          positivity
        unfold fastCubic at hfu
        linarith only [hfu, hfac, hnonneg, hd_neg']
      let b : ℝ := 2 - 3 * d
      have hb_gt : 1 ≤ b := by linarith only [hd_neg']
      have hf_p1 : 0 < fastCubic 1 d := by unfold fastCubic; linarith only [hd_neg']
      have hf_b : fastCubic b d < 0 := by
        have hval : fastCubic b d = -(9 * (-d) ^ 3 + 18 * (-d) ^ 2 + 8 * (-d) + 2 / 3) := by
          unfold fastCubic; simp only [b]; ring
        rw [hval]
        have hd0 : 0 < -d := by linarith only [hd_neg']
        linarith only [show 0 < 9 * (-d) ^ 3 + 18 * (-d) ^ 2 + 8 * (-d) + 2 / 3 by positivity]
      rcases intermediate_value_Icc' hb_gt (hcont d).continuousOn
        ⟨le_of_lt hf_b, le_of_lt hf_p1⟩ with ⟨u, _, hfu⟩
      exact ⟨u, hfu, fun v hfv => huniq_hi d v u (hroot_gt v hfv) (hroot_gt u hfu) hfv hfu⟩

/-! ### Solution Theorem 4: 3D Equilibrium Uniqueness, Involution Symmetry & Discriminant Audit -/

/-- **Theorem 4 (3D Equilibrium Reduction, Uniqueness, Involution Symmetry & Discriminant Erratum)**:
    1. For `ValidFHRParams P`, `(u_1, u_2, u_3)` is an equilibrium iff `eqCubic P u_1 = 0`,
       `u_2 = (u_1 + ς_1)/ς_2`, and `u_3 = (ς_3 - u_1)/ς_4`.
    2. Whenever `1 / ς_2 + 1 / ς_4 ≥ 1` (in particular for ALL `ς_2 > 0` when `ς_4 = 1`), the
       3D FH-R system admits a **unique** real equilibrium `(u_1*, u_2*, u_3*)`.
    3. **Exact Involution Symmetry**: reflecting `ℑ ↦ 2 I_mid - ℑ` (about `I_mid = ς_1/ς_2 - ς_3/ς_4`)
       maps `u_1* ↦ -u_1*`, leaving `u_1*^2`, `charPoly3D`, and `hopfDisc3D` identically invariant.
    4. **Published Cubic Discriminant Erratum**: for `ς_4 = 1, ς_2 > 0`, `exactEqDisc P < 0`
       unconditionally, whereas the paper's misprinted `paperPrintedEqDisc` flips sign to `+32 > 0`
       at `ς_1 = -2, ς_2 = 1, ς_3 = 0, ℑ = -2` (while `exactEqDisc = -108 < 0`) and disagrees with
       `exactEqDisc` at the benchmark `paperBenchParams (1/4)`. -/
theorem solution_equilibrium_uniqueness_involution_and_discriminant_audit :
    (∀ (P : FHRParams), ValidFHRParams P → ∀ u1 u2 u3 : ℝ,
      IsFHREquilibrium P u1 u2 u3 ↔
        eqCubic P u1 = 0 ∧ u2 = (u1 + P.s1) / P.s2 ∧ u3 = (P.s3 - u1) / P.s4) ∧
    (∀ (P : FHRParams), ValidFHRParams P → 1 ≤ 1 / P.s2 + 1 / P.s4 →
      ∃! u1 : ℝ, ∃ u2 u3 : ℝ, IsFHREquilibrium P u1 u2 u3) ∧
    (∀ (P : FHRParams) (u1 z : ℝ),
      let Pref : FHRParams := { P with I_ext := 2 * midCurrent P - P.I_ext }
      eqCubic Pref (-u1) = -eqCubic P u1 ∧
      charPoly3D P.s2 P.rho (-u1) z = charPoly3D P.s2 P.rho u1 z ∧
      hopfDisc3D P.s2 P.rho (-u1) = hopfDisc3D P.s2 P.rho u1) ∧
    ((∀ P : FHRParams, 0 < P.s2 → exactEqDisc P < 0) ∧
      exactEqDisc (paperBenchParams (1 / 4)) ≠ paperPrintedEqDisc (paperBenchParams (1 / 4)) ∧
      (let Pbad : FHRParams := ⟨-2, 1, 0, 1, 2 / 25, 4 / 625, -2⟩;
        exactEqDisc Pbad = -108 ∧ paperPrintedEqDisc Pbad = 32)) := by
  have heq_char : ∀ (P : FHRParams), ValidFHRParams P → ∀ u1 u2 u3 : ℝ,
      IsFHREquilibrium P u1 u2 u3 ↔
        eqCubic P u1 = 0 ∧ u2 = (u1 + P.s1) / P.s2 ∧ u3 = (P.s3 - u1) / P.s4 := by
    intro P ⟨hs2, hs4, hrho, hmu⟩ u1 u2 u3
    have hs2ne : P.s2 ≠ 0 := ne_of_gt hs2
    have hs4ne : P.s4 ≠ 0 := ne_of_gt hs4
    have hrhone : P.rho ≠ 0 := ne_of_gt hrho
    have hmune : P.mu ≠ 0 := ne_of_gt hmu
    unfold IsFHREquilibrium fhrRHS1 fhrRHS2 fhrRHS3 eqCubic
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hu2_raw : P.s1 + u1 - P.s2 * u2 = 0 := (mul_eq_zero.mp h2).resolve_left hrhone
      have hu3_raw : P.s3 - u1 - P.s4 * u3 = 0 := (mul_eq_zero.mp h3).resolve_left hmune
      have hu2 : u2 = (u1 + P.s1) / P.s2 := by field_simp [hs2ne]; linarith only [hu2_raw]
      have hu3 : u3 = (P.s3 - u1) / P.s4 := by field_simp [hs4ne]; linarith only [hu3_raw]
      refine ⟨?_, hu2, hu3⟩
      rw [hu2, hu3] at h1
      field_simp [hs2ne, hs4ne] at h1 ⊢
      linarith only [h1]
    · rintro ⟨hc, hu2, hu3⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [hu2, hu3]
        field_simp [hs2ne, hs4ne] at hc ⊢
        linarith only [hc]
      · rw [hu2]; field_simp [hs2ne]; ring
      · rw [hu3]; field_simp [hs4ne]; ring
  refine ⟨heq_char, ?_, ?_, ?_⟩
  · intro P hP hcoeff
    let p : ℝ := 3 * (1 / P.s2 + 1 / P.s4 - 1)
    let q : ℝ := 3 * (P.s1 / P.s2 - P.s3 / P.s4 - P.I_ext)
    have hp0 : 0 ≤ p := by linarith only [hcoeff]
    have hstrict : StrictMono (eqCubic P) := by
      intro a b hab
      have hdiff : eqCubic P b - eqCubic P a = (b - a) * (a ^ 2 + a * b + b ^ 2 + p) := by
        unfold eqCubic; simp only [p]; ring
      have hquad : 0 < a ^ 2 + a * b + b ^ 2 := by
        have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
        have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg _
        linarith only [hba, hsq]
      have hpos : 0 < (b - a) * (a ^ 2 + a * b + b ^ 2 + p) :=
        mul_pos (sub_pos.mpr hab) (by linarith only [hquad, hp0])
      linarith only [hdiff, hpos]
    let M : ℝ := |q| + 1
    have hM1 : 1 ≤ M := by linarith only [abs_nonneg q]
    have hM2 : M ≤ M ^ 2 := by nlinarith only [hM1]
    have hM3 : M ≤ M ^ 3 := by nlinarith only [hM1, hM2]
    have hf_lo : eqCubic P (-M) ≤ 0 := by
      have hval : eqCubic P (-M) = -M ^ 3 - p * M + q := by unfold eqCubic; simp only [p, q]; ring
      rw [hval]
      have hq : q ≤ |q| := le_abs_self q
      have hpM : 0 ≤ p * M := mul_nonneg hp0 (by linarith only [hM1])
      linarith only [hM3, hq, hpM]
    have hf_hi : 0 ≤ eqCubic P M := by
      have hval : eqCubic P M = M ^ 3 + p * M + q := by unfold eqCubic; simp only [p, q]
      rw [hval]
      have hq : -|q| ≤ q := neg_abs_le q
      have hpM : 0 ≤ p * M := mul_nonneg hp0 (by linarith only [hM1])
      linarith only [hM3, hq, hpM]
    have hcont : Continuous (eqCubic P) := by unfold eqCubic; fun_prop
    rcases intermediate_value_Icc (by linarith only [hM1] : -M ≤ M) hcont.continuousOn
      ⟨hf_lo, hf_hi⟩ with ⟨u1, _, hu1⟩
    refine ⟨u1, ⟨(u1 + P.s1) / P.s2, (P.s3 - u1) / P.s4, (heq_char P hP _ _ _).mpr ⟨hu1, rfl, rfl⟩⟩, ?_⟩
    rintro v ⟨v2, v3, hv⟩
    have hv1 : eqCubic P v = 0 := ((heq_char P hP v v2 v3).mp hv).1
    exact hstrict.injective (by rw [hv1, hu1])
  · intro P u1 z
    refine ⟨?_, ?_, ?_⟩
    · unfold eqCubic midCurrent; ring
    · unfold charPoly3D charC1 charC2 charC3; ring
    · unfold hopfDisc3D charC1 charC2 charC3; ring
  · refine ⟨?_, ?_, ?_⟩
    · intro P hs2
      unfold exactEqDisc
      have h1 : 0 < 4 * (3 / P.s2) ^ 3 := by positivity
      have h2 : 0 ≤ 27 * (3 * P.s1 / P.s2 - 3 * P.s3 - 3 * P.I_ext) ^ 2 := by positivity
      linarith only [h1, h2]
    · unfold exactEqDisc paperPrintedEqDisc paperBenchParams; norm_num
    · dsimp only
      unfold exactEqDisc paperPrintedEqDisc
      norm_num

/-! ### Solution Theorem 5: Folded Singularities (Eqs. 4.5–4.6) & Spectral / Arithmetic Errata -/

/-- **Theorem 5 (Folded Singularities, Universal Trace Constraint & Published Spectral Errata)**:
    1. On each fold curve `u_1* = sgn ∈ {-1, 1}`, `(sgn, foldedU3 P sgn)` is the exact folded
       singularity of Eq. (4.5) lying on `Ψ_0` (`foldedU2 = (ς_1 + sgn)/ς_2`,
       `foldedU3 = (ς_1 + sgn)/ς_2 - 2*sgn/3 - ℑ`), which strictly disagrees with the paper's
       printed formula `ς_1/ς_2 - (2 + 3 sgn ℑ)` at `paperBenchParams (201/1000)`.
    2. The 2×2 folded Jacobian `foldedJac2D` (Eq. 4.6) has universal trace `-1`, determinant
       `D = -2 ρ ς_2 u_1* (ς_3 - u_1* - ς_4 u_3*)`, and characteristic polynomial `μ^2 + μ + D`.
    3. Every non-real complex eigenvalue `μ` of `foldedJac2D` MUST have `μ.re = -1/2`, and any
       real eigenvalue pair `(μ_1, μ_2)` MUST satisfy `μ_1 + μ_2 = -1`. This formally refutes:
       - the paper's claimed `μ_{1,2} = -0.856601 ± 0.887345 i` and `μ_{3,4} = -0.44785 ± 0.567892 i`
         for the 2×2 matrix (4.6);
       - the paper's claimed real pair `(-0.9844556, -0.0265734)` at `ℑ = 0.201` (sum `-1.011029 ≠ -1`);
       - the paper's impossible folded-node inequality `2 ϱ_2 + 3 < 1/ℵ < 2 ϱ_2 + 1`. -/
theorem solution_folded_singularity_classification_and_spectral_errata :
    (∀ (P : FHRParams), ValidFHRParams P → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      desingRHS1 P sgn (foldedU3 P sgn) = 0 ∧
      desingRHS3 P sgn (foldedU3 P sgn) = 0 ∧
      OnCriticalManifold P sgn (foldedU2 P sgn) (foldedU3 P sgn)) ∧
    (foldedU3 (paperBenchParams (201 / 1000)) (-1) ≠
      paperFoldedU3 (paperBenchParams (201 / 1000)) (-1) ∧
     foldedU3 (paperBenchParams (201 / 1000)) 1 ≠
      paperFoldedU3 (paperBenchParams (201 / 1000)) 1) ∧
    (∀ (P : FHRParams) (u1 u3 μ : ℝ),
      Matrix.trace (foldedJac2D P u1 u3) = -1 ∧
      (foldedJac2D P u1 u3).det = -2 * P.rho * P.s2 * u1 * (P.s3 - u1 - P.s4 * u3) ∧
      (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - foldedJac2D P u1 u3).det =
        μ ^ 2 + μ + (foldedJac2D P u1 u3).det) ∧
    (∀ (D : ℝ) (μ : ℂ), μ ^ 2 + μ + (D : ℂ) = 0 → μ.im ≠ 0 → μ.re = -1 / 2) ∧
    ((∀ D : ℝ,
        (⟨-856601 / 1000000, 887345 / 1000000⟩ : ℂ) ^ 2 +
          ⟨-856601 / 1000000, 887345 / 1000000⟩ + (D : ℂ) ≠ 0 ∧
        (⟨-44785 / 100000, 567892 / 1000000⟩ : ℂ) ^ 2 +
          ⟨-44785 / 100000, 567892 / 1000000⟩ + (D : ℂ) ≠ 0) ∧
      ((-9844556 / 10000000 : ℝ) + (-265734 / 10000000) ≠ -1) ∧
      (∀ k x : ℝ, ¬ (2 * k + 3 < x ∧ x < 2 * k + 1))) := by
  have hcmplx : ∀ (D : ℝ) (μ : ℂ), μ ^ 2 + μ + (D : ℂ) = 0 → μ.im ≠ 0 → μ.re = -1 / 2 := by
    intro D μ hroot him
    have him0 : (μ ^ 2 + μ + (D : ℂ)).im = 0 := by rw [hroot]; rfl
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, add_zero] at him0
    have hfac : μ.im * (2 * μ.re + 1) = 0 := by linarith only [him0]
    have hre : 2 * μ.re + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left him
    linarith only [hre]
  refine ⟨?_, ?_, ?_, hcmplx, ?_⟩
  · intro P ⟨hs2, _, _, _⟩ sgn hsgn
    have hs2ne : P.s2 ≠ 0 := ne_of_gt hs2
    refine ⟨?_, ?_, ?_⟩
    · unfold desingRHS1 foldedU3
      field_simp [hs2ne]
      ring
    · unfold desingRHS3
      rcases hsgn with rfl | rfl <;> ring
    · unfold OnCriticalManifold fhrRHS1 foldedU2 foldedU3
      ring
  · unfold foldedU3 paperFoldedU3 paperBenchParams
    norm_num
  · intro P u1 u3 μ
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.trace, foldedJac2D]
    · simp [Matrix.det_fin_two, foldedJac2D]; ring
    · simp [Matrix.det_fin_two, foldedJac2D]; ring
  · refine ⟨fun D => ⟨?_, ?_⟩, by norm_num, fun k x ⟨h1, h2⟩ => by linarith only [h1, h2]⟩
    · intro h
      have hre := hcmplx D ⟨-856601 / 1000000, 887345 / 1000000⟩ h (by norm_num)
      norm_num at hre
    · intro h
      have hre := hcmplx D ⟨-44785 / 100000, 567892 / 1000000⟩ h (by norm_num)
      norm_num at hre

/-! ### Solution Theorem 6: 3×3 Jacobian (Eq. 4.7), Characteristic Polynomial Erratum & Outer-Branch Stability -/

/-- **Theorem 6 (3×3 Jacobian Determinant, Published `P_1` Defect & Universal Outer-Branch Stability)**:
    For the 3×3 Jacobian `jac3D P u_1` (Eq. 4.7, `μ = ρ^2, ς_4 = 1`):
    1. `det(jac3D P u_1) = -ρ^3 (1 + ς_2 u_1^2) < 0` unconditionally for all `ρ, ς_2 > 0`;
    2. `det(z I_3 - jac3D P u_1) = charPoly3D P.s2 P.rho u_1 z`, whereas the paper's printed
       `paperCharPoly3D` differs by the exact nonzero defect `-ς_2 ρ^2 (1 - ρ) z`;
    3. **Universal Outer-Branch Stability**: for ALL `ς_2 > 0, ρ > 0` and ALL `|u_1| ≥ 1`,
       `c_1 > 0`, `c_2 > 0`, `c_3 > 0`, AND `hopfDisc3D = c_1 c_2 - c_3 > 0` unconditionally!
       Hence every continuous Hopf bifurcation MUST lie strictly inside the repelling branch `|u_1| < 1`. -/
theorem solution_jacobian_charpoly_erratum_and_universal_branch_stability :
    (∀ (P : FHRParams) (u1 z : ℝ),
      (jac3D P u1).det = -charC3 P.s2 P.rho u1 ∧
      (z • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jac3D P u1).det = charPoly3D P.s2 P.rho u1 z ∧
      charPoly3D P.s2 P.rho u1 z - paperCharPoly3D P.s2 P.rho u1 z =
        -P.s2 * P.rho ^ 2 * (1 - P.rho) * z) ∧
    (∀ (s2 rho u1 : ℝ), 0 < s2 → 0 < rho →
      0 < charC3 s2 rho u1 ∧
      (1 ≤ u1 ^ 2 →
        0 < charC1 s2 rho u1 ∧ 0 < charC2 s2 rho u1 ∧ 0 < hopfDisc3D s2 rho u1)) := by
  refine ⟨?_, ?_⟩
  · intro P u1 z
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.det_fin_three, jac3D, charC3]; ring
    · simp [Matrix.det_fin_three, jac3D, charPoly3D, charC1, charC2, charC3]; ring
    · unfold charPoly3D paperCharPoly3D charC2 paperCharC2; ring
  · intro s2 rho u1 hs2 hrho
    refine ⟨?_, ?_⟩
    · unfold charC3
      have hsq : 0 ≤ u1 ^ 2 := sq_nonneg u1
      have h1 : 0 < 1 + s2 * u1 ^ 2 := by nlinarith only [hs2, hsq]
      exact mul_pos (pow_pos hrho 3) h1
    · intro hu1
      set t : ℝ := u1 ^ 2 - 1 with ht_def
      have ht0 : 0 ≤ t := by linarith only [hu1]
      have hu1_eq : u1 ^ 2 = t + 1 := by linarith only [ht_def]
      refine ⟨?_, ?_, ?_⟩
      · unfold charC1
        rw [hu1_eq]
        have h1 : 0 < rho * s2 := mul_pos hrho hs2
        have h2 : 0 < rho ^ 2 := sq_pos_of_pos hrho
        linarith only [ht0, h1, h2]
      · unfold charC2
        have hfac : rho - rho * s2 + s2 * rho ^ 3 + s2 * rho * u1 ^ 2 + rho ^ 2 * u1 ^ 2 =
            rho + rho ^ 2 + s2 * rho ^ 3 + (s2 * rho + rho ^ 2) * t := by
          rw [hu1_eq]; ring
        rw [hfac]
        have h1 : 0 < rho + rho ^ 2 + s2 * rho ^ 3 := by positivity
        have h2 : 0 ≤ (s2 * rho + rho ^ 2) * t := by positivity
        linarith only [h1, h2]
      · unfold hopfDisc3D charC1 charC2 charC3
        have hfac :
            (u1 ^ 2 - 1 + rho * s2 + rho ^ 2) *
              (rho - rho * s2 + s2 * rho ^ 3 + s2 * rho * u1 ^ 2 + rho ^ 2 * u1 ^ 2) -
              rho ^ 3 * (1 + s2 * u1 ^ 2) =
            (rho * s2 + rho ^ 2) * t ^ 2 +
            (rho + rho ^ 2 + rho ^ 2 * s2 ^ 2 + 2 * rho ^ 3 * s2 + rho ^ 4) * t +
            (rho ^ 2 * s2 + rho ^ 4 + rho ^ 4 * s2 ^ 2 + rho ^ 5 * s2) := by
          rw [hu1_eq]; ring
        rw [hfac]
        have h1 : 0 ≤ (rho * s2 + rho ^ 2) * t ^ 2 := by positivity
        have h2 : 0 ≤ (rho + rho ^ 2 + rho ^ 2 * s2 ^ 2 + 2 * rho ^ 3 * s2 + rho ^ 4) * t := by
          positivity
        have h3 : 0 < rho ^ 2 * s2 + rho ^ 4 + rho ^ 4 * s2 ^ 2 + rho ^ 5 * s2 := by positivity
        linarith only [h1, h2, h3]

/-! ### Solution Theorem 7: Benchmark Symmetric Hopf Threshold & Equilibrium Residual Audit -/

/-- **Theorem 7 (Exact Symmetric Hopf Threshold & Equilibrium Residual Audit on Benchmark Slice)**:
    On the Section 4 benchmark slice (`ς_1 = 0.7, ς_2 = 0.8, ς_3 = -0.775, ς_4 = 1, ρ = 0.08`):
    1. Exact midpoint current is `midCurrent = 33/20 = 1.65`;
    2. Exact Hopf polynomial `hopfDisc3D (4/5) (2/25) u = (44/625) u^4 - (19314/390625) u^2 - 769842/48828125`
       crosses zero uniquely in `(0, ∞)` at `u_H ∈ (969/1000, 97/100)`, yielding an exact symmetric
       pair of continuous Hopf bifurcation currents `I_H^- ∈ (13/100, 14/100)` (`≈ 0.1338`) and
       `I_H^+ = 33/10 - I_H^- ∈ (316/100, 317/100)` (`≈ 3.1662`);
    3. Audits the published Hopf pair (`0.13556`, `3.26674`) whose midpoint `1.70115 ≠ 1.65`
       violates involution symmetry, and audits the paper's claimed equilibrium at `ℑ = 0.25`,
       `(-0.97241, 0.192345, -0.33659)`, which leaves strictly nonzero residuals in Eqs. (3.1b,c). -/
theorem solution_benchmark_symmetric_hopf_and_shilnikov_audit :
    (∀ I : ℝ, midCurrent (paperBenchParams I) = 33 / 20) ∧
    (∃! uH : ℝ, 0 < uH ∧ hopfDisc3D (4 / 5) (2 / 25) uH = 0) ∧
    (∃ uH : ℝ, 969 / 1000 < uH ∧ uH < 97 / 100 ∧
      hopfDisc3D (4 / 5) (2 / 25) uH = 0 ∧
      let I_minus : ℝ := (-uH) ^ 3 / 3 + (-uH) / (4 / 5) + 33 / 20
      let I_plus : ℝ := uH ^ 3 / 3 + uH / (4 / 5) + 33 / 20
      13 / 100 < I_minus ∧ I_minus < 14 / 100 ∧
      316 / 100 < I_plus ∧ I_plus < 317 / 100 ∧
      (I_minus + I_plus) / 2 = 33 / 20 ∧
      eqCubic (paperBenchParams I_minus) (-uH) = 0 ∧
      eqCubic (paperBenchParams I_plus) uH = 0) ∧
    (((13556 / 100000 : ℝ) + 326674 / 100000) / 2 ≠ 33 / 20 ∧
      fhrRHS2 (paperBenchParams (1 / 4)) (-97241 / 100000) (192345 / 1000000) ≠ 0 ∧
      fhrRHS3 (paperBenchParams (1 / 4)) (-97241 / 100000) (-33659 / 100000) ≠ 0) := by
  have hpoly : ∀ u : ℝ, hopfDisc3D (4 / 5) (2 / 25) u =
      (44 / 625) * u ^ 4 - (19314 / 390625) * u ^ 2 - 769842 / 48828125 := by
    intro u; unfold hopfDisc3D charC1 charC2 charC3; ring
  have hlo : hopfDisc3D (4 / 5) (2 / 25) (969 / 1000) < 0 := by rw [hpoly]; norm_num
  have hhi : 0 < hopfDisc3D (4 / 5) (2 / 25) (97 / 100) := by rw [hpoly]; norm_num
  have hcont : Continuous (fun u : ℝ => hopfDisc3D (4 / 5) (2 / 25) u) := by
    unfold hopfDisc3D charC1 charC2 charC3; fun_prop
  rcases intermediate_value_Icc (by norm_num : (969 / 1000 : ℝ) ≤ 97 / 100)
    hcont.continuousOn ⟨le_of_lt hlo, le_of_lt hhi⟩ with ⟨uH, ⟨hu_ge, hu_le⟩, huH_zero⟩
  dsimp only at huH_zero
  have huH_gt : 969 / 1000 < uH :=
    lt_of_le_of_ne hu_ge fun heq => by rw [← heq] at huH_zero; linarith only [huH_zero, hlo]
  have huH_lt : uH < 97 / 100 :=
    lt_of_le_of_ne hu_le fun heq => by rw [heq] at huH_zero; linarith only [huH_zero, hhi]
  have huH_uniq : ∀ v : ℝ, 0 < v → hopfDisc3D (4 / 5) (2 / 25) v = 0 → v = uH := by
    intro v hv hfv
    have hsub : hopfDisc3D (4 / 5) (2 / 25) v - hopfDisc3D (4 / 5) (2 / 25) uH =
        (v ^ 2 - uH ^ 2) * ((44 / 625) * (v ^ 2 + uH ^ 2) - 19314 / 390625) := by
      rw [hpoly, hpoly]; ring
    rw [hfv, huH_zero, sub_self] at hsub
    have hpos_fac : 0 < (44 / 625 : ℝ) * (v ^ 2 + uH ^ 2) - 19314 / 390625 := by
      have hu2 : (969 / 1000 : ℝ) ^ 2 < uH ^ 2 := by nlinarith only [huH_gt]
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
      nlinarith only [hu2, hv2]
    rcases mul_eq_zero.mp hsub.symm with hsq | h2
    · have hfac : (v - uH) * (v + uH) = 0 := by linarith only [hsq]
      rcases mul_eq_zero.mp hfac with hm | hp
      · linarith only [hm]
      · linarith only [hp, hv, huH_gt]
    · linarith only [hpos_fac, h2]
  refine ⟨fun I => by unfold midCurrent paperBenchParams; norm_num,
    ⟨uH, ⟨by linarith only [huH_gt], huH_zero⟩, fun v ⟨hv, hfv⟩ => huH_uniq v hv hfv⟩,
    ?_, ?_⟩
  · refine ⟨uH, huH_gt, huH_lt, huH_zero, ?_⟩
    dsimp only
    have hu3_lo : (969 / 1000 : ℝ) ^ (3 : ℕ) < uH ^ (3 : ℕ) :=
      pow_lt_pow_left₀ huH_gt (by norm_num) (by norm_num)
    have hu3_hi : uH ^ (3 : ℕ) < (97 / 100 : ℝ) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ huH_lt (by linarith only [huH_gt]) (by norm_num)
    refine ⟨by linarith only [huH_lt, hu3_hi], by linarith only [huH_gt, hu3_lo],
      by linarith only [huH_gt, hu3_lo], by linarith only [huH_lt, hu3_hi], by ring, ?_, ?_⟩
    · unfold eqCubic paperBenchParams; ring
    · unfold eqCubic paperBenchParams; ring
  · refine ⟨by norm_num, ?_, ?_⟩
    · unfold fhrRHS2 paperBenchParams; norm_num
    · unfold fhrRHS3 paperBenchParams; norm_num

/-! ### Solution Theorem 8: Čermák–Győri–Nejedlá Stability Region `U^χ` & Fractional Stabilization -/

/-- **Theorem 8 (Čermák–Győri–Nejedlá Stability Region `U^χ`, Fractional Stabilization & Erratum Audit)**:
    For the discrete fractional stability region `InCermakRegion χ z` (Lemma 2.1, Eq. 2.8):
    1. **Exact Negative-Real Interval**: for any negative real eigenvalue `r < 0` and `χ ∈ (0, 1]`,
       `InCermakRegion χ (r : ℂ) ↔ -((2 : ℝ) ^ χ) < r` (recovering `(-2, 0)` at `χ = 1`);
    2. **Right-Half-Plane Sector Expansion**: every right-half-plane complex eigenvalue `z`
       (`z.re > 0, z.im ≠ 0`) is UNSTABLE at integer order `χ = 1`, yet enters the Čermák
       argument sector `|arg z| > χ π / 2` for all `0 < χ < (2 / π) |arg z|`;
    3. **Certified Fractional Stabilization Witness (`z_0 = 1/20 + (1/4) i`, `χ = 7/10`)**:
       matching the Section 4 benchmark saddle-focus at `ℑ = 0.25`, `z_0` is UNSTABLE at
       integer order (`¬ InCermakRegion 1 z_0`) yet strictly stabilized at fractional order
       `χ = 7/10` (`InCermakRegion (7/10) z_0`);
    4. **Audit of Published `|arg(λ_{1,2,3})| < 1.1` Error**: for every negative real eigenvalue
       `r < 0`, `|arg(r)| = π > 3 > 11/10`, directly refuting the paper's claim that all three
       saddle-focus eigenvalues satisfy `|arg(λ_{1,2,3})| < 1.1`. -/
theorem solution_cermak_discrete_fractional_stability_and_stabilization :
    (∀ {χ r : ℝ}, 0 < χ → χ ≤ 1 → r < 0 →
      (InCermakRegion χ (r : ℂ) ↔ -((2 : ℝ) ^ χ) < r)) ∧
    (∀ z : ℂ, 0 < z.re → z.im ≠ 0 →
      ¬ InCermakRegion 1 z ∧
      (∀ χ : ℝ, 0 < χ → χ < (2 / Real.pi) * |Complex.arg z| →
        |Complex.arg z| > χ * Real.pi / 2)) ∧
    (let z0 : ℂ := ⟨1 / 20, 1 / 4⟩;
      ¬ InCermakRegion 1 z0 ∧ InCermakRegion (7 / 10) z0) ∧
    (∀ r : ℝ, r < 0 → |Complex.arg (r : ℂ)| = Real.pi ∧ (11 / 10 : ℝ) < |Complex.arg (r : ℂ)|) := by
  have harg_neg : ∀ r : ℝ, r < 0 → |Complex.arg (r : ℂ)| = Real.pi := by
    intro r hr
    rw [Complex.arg_ofReal_of_neg hr, abs_of_pos Real.pi_pos]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hrhp : ∀ z : ℂ, 0 < z.re → z.im ≠ 0 →
      0 < |Complex.arg z| ∧ |Complex.arg z| < Real.pi / 2 := by
    intro z hre him
    have hz_ne : z ≠ 0 := by intro h0; rw [h0] at hre; simp at hre
    have hcos_pos : 0 < Real.cos (Complex.arg z) := by
      rw [Complex.cos_arg hz_ne]
      exact div_pos hre (norm_pos_iff.mpr hz_ne)
    have hmem := Complex.arg_mem_Ioc z
    have hlt_hi : Complex.arg z < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    have hlt_lo : -(Real.pi / 2) < Complex.arg z := by
      by_contra hle
      have hle' : Complex.arg z ≤ -(Real.pi / 2) := le_of_not_gt hle
      have hcos_nonpos : Real.cos (Complex.arg z) ≤ 0 := by
        have h1 : Real.cos (-Complex.arg z) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith only [hle'])
            (by linarith only [hmem.1, Real.pi_pos])
        rwa [Real.cos_neg] at h1
      linarith only [hcos_pos, hcos_nonpos]
    have hlt : |Complex.arg z| < Real.pi / 2 := abs_lt.mpr ⟨hlt_lo, hlt_hi⟩
    have hne0 : Complex.arg z ≠ 0 := by
      intro h0
      have harg_eq := Complex.arg_eq_zero_iff.mp h0
      exact him harg_eq.2
    exact ⟨abs_pos.mpr hne0, hlt⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro χ r hχ0 hχ1 hr
    unfold InCermakRegion
    rw [harg_neg r hr, sub_self, zero_div, Real.cos_zero, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr]
    have hsec : Real.pi > χ * Real.pi / 2 := by
      have h1 : χ * Real.pi ≤ Real.pi := mul_le_of_le_one_left (le_of_lt Real.pi_pos) hχ1
      linarith only [h1, Real.pi_pos]
    constructor
    · rintro ⟨_, _, _, hrad⟩; linarith only [hrad]
    · intro hlt; exact ⟨hχ0, hχ1, hsec, by linarith only [hlt]⟩
  · intro z hre him
    have harg := hrhp z hre him
    refine ⟨?_, ?_⟩
    · intro h1
      unfold InCermakRegion at h1
      linarith only [harg.2, h1.2.2.1]
    · intro χ _ hχlt
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hmul := mul_lt_mul_of_pos_right hχlt (half_pos Real.pi_pos)
      have hcancel : (2 / Real.pi) * |Complex.arg z| * (Real.pi / 2) = |Complex.arg z| := by
        field_simp [hpi_ne]
      linarith only [hmul, hcancel]
  · dsimp only
    let z0 : ℂ := ⟨1 / 20, 1 / 4⟩
    have hz0_re : (0 : ℝ) < z0.re := by simp [z0]
    have hz0_im : (0 : ℝ) < z0.im := by simp [z0]
    have hnot1 : ¬ InCermakRegion 1 z0 := by
      intro h1
      have harg := (hrhp z0 hz0_re (ne_of_gt hz0_im)).2
      unfold InCermakRegion at h1
      linarith only [harg, h1.2.2.1]
    refine ⟨hnot1, ?_⟩
    -- Certify `InCermakRegion (7/10) z0`:
    -- Step 1: ‖z0‖^2 = 13/200 and 5π/12 < arg z0 < π/2
    have hnorm_sq : ‖z0‖ ^ 2 = 13 / 200 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [z0]
      norm_num
    have hnorm_pos : 0 < ‖z0‖ := by
      have hne : z0 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [z0] at this
      exact norm_pos_iff.mpr hne
    have harg_pos : 0 < Complex.arg z0 := by
      have hsin_pos : 0 < Real.sin (Complex.arg z0) := by
        rw [Complex.sin_arg]
        exact div_pos hz0_im hnorm_pos
      have hmem := Complex.arg_mem_Ioc z0
      by_contra hle
      have hle' : Complex.arg z0 ≤ 0 := le_of_not_gt hle
      have hsin_nonpos : Real.sin (Complex.arg z0) ≤ 0 := by
        have h1 : 0 ≤ Real.sin (-Complex.arg z0) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hle']) (by linarith only [hmem.1])
        rw [Real.sin_neg] at h1
        linarith only [h1]
      linarith only [hsin_pos, hsin_nonpos]
    have harg_lt : Complex.arg z0 < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz0_re)
    have hcos_arg : Real.cos (Complex.arg z0) = (1 / 20) / ‖z0‖ := by
      simpa [z0] using Complex.cos_arg (show z0 ≠ 0 by
        intro h; have := congrArg Complex.re h; simp [z0] at this)
    have hcos_sq_arg : Real.cos (Complex.arg z0) ^ 2 = 1 / 26 := by
      rw [hcos_arg, div_pow, hnorm_sq]
      norm_num
    -- Step 2: cos(5π/12) > cos(arg z0), hence 5π/12 < arg z0
    have hcos_5pi12_pos : 0 < Real.cos (5 * Real.pi / 12) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
    have hcos_5pi12_sq : 1 / 16 < Real.cos (5 * Real.pi / 12) ^ 2 := by
      have hdouble : Real.cos (2 * (5 * Real.pi / 12)) =
          2 * Real.cos (5 * Real.pi / 12) ^ 2 - 1 := Real.cos_two_mul _
      have h56 : 2 * (5 * Real.pi / 12) = Real.pi - Real.pi / 6 := by ring
      rw [h56, Real.cos_pi_sub, Real.cos_pi_div_six] at hdouble
      have hsqrt3 : Real.sqrt 3 < 7 / 4 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      linarith only [hdouble, hsqrt3]
    have hcos_lt : Real.cos (Complex.arg z0) < Real.cos (5 * Real.pi / 12) := by
      have hcos_a_pos : 0 < Real.cos (Complex.arg z0) := by
        rw [hcos_arg]; exact div_pos (by norm_num) hnorm_pos
      nlinarith only [hcos_sq_arg, hcos_5pi12_sq, hcos_5pi12_pos, hcos_a_pos]
    have harg_gt : 5 * Real.pi / 12 < Complex.arg z0 := by
      by_contra hle
      have hle' : Complex.arg z0 ≤ 5 * Real.pi / 12 := le_of_not_gt hle
      have hanti : Real.cos (5 * Real.pi / 12) ≤ Real.cos (Complex.arg z0) :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨le_of_lt harg_pos, by linarith only [harg_lt, Real.pi_pos]⟩
          ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩ hle'
      linarith only [hcos_lt, hanti]
    -- Step 3: Check sector condition and radius condition for χ = 7/10
    unfold InCermakRegion
    rw [abs_of_pos harg_pos]
    refine ⟨by norm_num, by norm_num, by linarith only [harg_gt, Real.pi_pos], ?_⟩
    -- Lower bound 2 * cos((arg z0 - π)/(13/10)) ≥ 1/5
    have hcos_even : Real.cos ((Complex.arg z0 - Real.pi) / (2 - 7 / 10)) =
        Real.cos ((Real.pi - Complex.arg z0) / (13 / 10)) := by
      rw [← Real.cos_neg]
      congr 1
      ring
    rw [hcos_even]
    have hphi_lt : (Real.pi - Complex.arg z0) / (13 / 10) < 35 * Real.pi / 78 := by
      linarith only [harg_gt]
    have hphi_pos : 0 < (Real.pi - Complex.arg z0) / (13 / 10) := by
      linarith only [harg_lt, Real.pi_pos]
    have hcos_ge : Real.cos (35 * Real.pi / 78) ≤
        Real.cos ((Real.pi - Complex.arg z0) / (13 / 10)) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨le_of_lt hphi_pos, by linarith only [hphi_lt, Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        (le_of_lt hphi_lt)
    have hcos_35 : (1 / 10 : ℝ) < Real.cos (35 * Real.pi / 78) := by
      have hshift : 35 * Real.pi / 78 = Real.pi / 2 - 2 * Real.pi / 39 := by ring
      rw [hshift, Real.cos_pi_div_two_sub]
      have hu0 : 0 ≤ 2 * Real.pi / 39 := by linarith only [Real.pi_pos]
      have hsin_lb := sin_ge_sub_cube hu0
      have hu_lo : (2 / 13 : ℝ) < 2 * Real.pi / 39 := by linarith only [hpi3]
      have hu_hi : 2 * Real.pi / 39 < 8 / 39 := by linarith only [hpi4]
      have hu3 : (2 * Real.pi / 39) ^ (3 : ℕ) < (8 / 39 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hu_hi hu0 (by norm_num)
      linarith only [hsin_lb, hu_lo, hu3]
    have hbase_gt : (1 / 5 : ℝ) < 2 * Real.cos ((Real.pi - Complex.arg z0) / (13 / 10)) := by
      linarith only [hcos_ge, hcos_35]
    have hpow_gt : (1 / 5 : ℝ) ^ (7 / 10 : ℝ) <
        (2 * Real.cos ((Real.pi - Complex.arg z0) / (13 / 10))) ^ (7 / 10 : ℝ) :=
      Real.rpow_lt_rpow (by norm_num) hbase_gt (by norm_num)
    have hnorm_lt_pow : ‖z0‖ < (1 / 5 : ℝ) ^ (7 / 10 : ℝ) := by
      have h10 : ‖z0‖ ^ (10 : ℕ) < ((1 / 5 : ℝ) ^ (7 / 10 : ℝ)) ^ (10 : ℕ) := by
        have hLHS : ‖z0‖ ^ (10 : ℕ) = (13 / 200 : ℝ) ^ (5 : ℕ) := by
          have h : ‖z0‖ ^ (10 : ℕ) = (‖z0‖ ^ 2) ^ (5 : ℕ) := by ring
          rw [h, hnorm_sq]
        have hRHS : ((1 / 5 : ℝ) ^ (7 / 10 : ℝ)) ^ (10 : ℕ) = (1 / 5 : ℝ) ^ (7 : ℕ) := by
          rw [← Real.rpow_natCast ((1 / 5 : ℝ) ^ (7 / 10 : ℝ)) 10,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 5)]
          norm_num
        rw [hLHS, hRHS]
        norm_num
      by_contra hge
      have hge' : (1 / 5 : ℝ) ^ (7 / 10 : ℝ) ≤ ‖z0‖ := le_of_not_gt hge
      have hpow_ge : ((1 / 5 : ℝ) ^ (7 / 10 : ℝ)) ^ (10 : ℕ) ≤ ‖z0‖ ^ (10 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hge' 10
      linarith only [h10, hpow_ge]
    exact lt_trans hnorm_lt_pow hpow_gt
  · intro r hr
    rw [harg_neg r hr]
    exact ⟨rfl, by linarith only [hpi3]⟩

end

end BioProblems.DiscreteFractionalNeuralMMO
