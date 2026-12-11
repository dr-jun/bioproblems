import BioProblems.Statements.MotorCortexRNNDynamics

/-!
# Verified Proofs for Motor-Cortex Regularized RNN Dynamics

Machine-checked Lean 4 proofs for Sussillo, Churchland, Kaufman & Shenoy (2015),
*Nature Neuroscience* 18:1025–1033 (`PMC5113297`, DOI `10.1038/nn.4042`):
1. Continuous-time RNN invariant box, `tanh`/`rectTanh` saturation & `1`-Lipschitzness,
   exponential ODE trapping, and Euler invariance (`solution_rnn_invariant_box`).
2. Operator-norm contraction stability for `‖J‖_2 ≤ g < 1`, Frobenius domination,
   fixed-point uniqueness, linearized timescale-`τ` decay, and discrete Euler contraction
   (`solution_contraction_stability`).
3. EMG squared-error + `L_2`/rate/Jacobian regularized loss convexity, `2α`-strong convexity
   and readout-minimizer uniqueness, and exact direct derivative & convexity of `R_J`
   (`solution_regularized_loss_convexity`).
-/

namespace BioProblems.Proofs.MotorCortexRNNDynamics

open BioProblems.Statements.MotorCortexRNNDynamics

/-! ### Helper Lemmas: `Real.tanh`, `rectTanh`, and ODE Monotonicity -/

private lemma abs_tanh_lt_one (z : ℝ) : |Real.tanh z| < 1 := by
  have hcosh : 0 < Real.cosh z := Real.cosh_pos z
  have hsq : Real.sinh z ^ 2 < Real.cosh z ^ 2 := by
    have h := Real.cosh_sq_sub_sinh_sq z
    linarith
  have habs : |Real.sinh z| < Real.cosh z := by
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_pos hcosh] at h
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos hcosh]
  exact (div_lt_one hcosh).mpr habs

private lemma hasDerivAt_tanh' (z : ℝ) :
    HasDerivAt Real.tanh (1 - (Real.tanh z) ^ 2) z := by
  have hcosh : Real.cosh z ≠ 0 := ne_of_gt (Real.cosh_pos z)
  have hdiv :
      HasDerivAt (fun u => Real.sinh u / Real.cosh u)
        ((Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2) z :=
    (Real.hasDerivAt_sinh z).div (Real.hasDerivAt_cosh z) hcosh
  have hfun : (fun u => Real.sinh u / Real.cosh u) = Real.tanh :=
    funext fun u => (Real.tanh_eq_sinh_div_cosh u).symm
  rw [hfun] at hdiv
  have hval :
      (Real.cosh z * Real.cosh z - Real.sinh z * Real.sinh z) / Real.cosh z ^ 2 =
        1 - (Real.tanh z) ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
  rwa [hval] at hdiv

private lemma tanh_lipschitz (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ |x - y| := by
  have hf1 : Monotone (fun u : ℝ => u - Real.tanh u) := by
    apply monotone_of_deriv_nonneg
    · intro u
      exact ((hasDerivAt_id u).sub (hasDerivAt_tanh' u)).differentiableAt
    · intro u
      have hd : HasDerivAt (fun s : ℝ => s - Real.tanh s) (1 - (1 - (Real.tanh u) ^ 2)) u :=
        (hasDerivAt_id u).sub (hasDerivAt_tanh' u)
      rw [hd.deriv]
      have hsq : 0 ≤ (Real.tanh u) ^ 2 := sq_nonneg _
      linarith
  have hf2 : Monotone (fun u : ℝ => u + Real.tanh u) := by
    apply monotone_of_deriv_nonneg
    · intro u
      exact ((hasDerivAt_id u).add (hasDerivAt_tanh' u)).differentiableAt
    · intro u
      have hd : HasDerivAt (fun s : ℝ => s + Real.tanh s) (1 + (1 - (Real.tanh u) ^ 2)) u :=
        (hasDerivAt_id u).add (hasDerivAt_tanh' u)
      rw [hd.deriv]
      have hlt : |Real.tanh u| < 1 := abs_tanh_lt_one u
      have hsq : (Real.tanh u) ^ 2 < 1 := by
        have h1 : (Real.tanh u) ^ 2 = |Real.tanh u| ^ 2 := (sq_abs _).symm
        rw [h1]
        nlinarith [abs_nonneg (Real.tanh u)]
      linarith
  rcases le_total x y with hxy | hyx
  · have h1 : x - Real.tanh x ≤ y - Real.tanh y := hf1 hxy
    have h2 : x + Real.tanh x ≤ y + Real.tanh y := hf2 hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_le]
    constructor <;> linarith
  · have h1 : y - Real.tanh y ≤ x - Real.tanh x := hf1 hyx
    have h2 : y + Real.tanh y ≤ x + Real.tanh x := hf2 hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le]
    constructor <;> linarith

private lemma rectTanh_bounds (z : ℝ) : 0 ≤ rectTanh z ∧ rectTanh z < 1 := by
  unfold rectTanh
  exact ⟨le_max_left _ _, max_lt zero_lt_one (abs_lt.mp (abs_tanh_lt_one z)).2⟩

private lemma rectTanh_lipschitz (x y : ℝ) : |rectTanh x - rectTanh y| ≤ |x - y| := by
  have hmax : |max (0 : ℝ) (Real.tanh x) - max (0 : ℝ) (Real.tanh y)| ≤
      |Real.tanh x - Real.tanh y| := by
    rw [abs_le]
    have h1 : Real.tanh x - Real.tanh y ≤ |Real.tanh x - Real.tanh y| := le_abs_self _
    have h2 : Real.tanh y - Real.tanh x ≤ |Real.tanh x - Real.tanh y| := by
      have := neg_le_abs (Real.tanh x - Real.tanh y)
      linarith
    constructor
    · have hle : max (0 : ℝ) (Real.tanh y) ≤
          max (0 : ℝ) (Real.tanh x) + |Real.tanh x - Real.tanh y| := by
        apply max_le
        · linarith [le_max_left (0 : ℝ) (Real.tanh x), abs_nonneg (Real.tanh x - Real.tanh y)]
        · linarith [le_max_right (0 : ℝ) (Real.tanh x)]
      linarith
    · have hle : max (0 : ℝ) (Real.tanh x) ≤
          max (0 : ℝ) (Real.tanh y) + |Real.tanh x - Real.tanh y| := by
        apply max_le
        · linarith [le_max_left (0 : ℝ) (Real.tanh y), abs_nonneg (Real.tanh x - Real.tanh y)]
        · linarith [le_max_right (0 : ℝ) (Real.tanh y)]
      linarith
  exact le_trans hmax (tanh_lipschitz x y)

private lemma monotoneOn_Ici_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Set.Ici (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hf t ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hf t ht0).deriv]
    exact hf' t ht0

private lemma antitoneOn_Ici_zero_of_hasDerivAt {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → f' t ≤ 0) :
    AntitoneOn f (Set.Ici (0 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
  · intro t ht
    exact (hf t ht).continuousAt.continuousWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    exact (hf t ht0).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
    rw [(hf t ht0).deriv]
    exact hf' t ht0

private lemma abs_sum_J_phi_le {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (φ : ℝ → ℝ) (hφ : ∀ z : ℝ, |φ z| ≤ 1) (x : Fin N → ℝ) (i : Fin N) :
    |∑ k : Fin N, J i k * φ (x k)| ≤ matInfNorm J := by
  calc |∑ k : Fin N, J i k * φ (x k)|
      ≤ ∑ k : Fin N, |J i k * φ (x k)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin N, |J i k| * |φ (x k)| := by simp_rw [abs_mul]
    _ ≤ ∑ k : Fin N, |J i k| * 1 :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hφ (x k)) (abs_nonneg _)
    _ = ∑ k : Fin N, |J i k| := by simp
    _ ≤ matInfNorm J :=
        Finset.le_sup' (fun j : Fin N => ∑ k : Fin N, |J j k|) (Finset.mem_univ i)

private lemma abs_forcing_le {N I : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ z : ℝ, |φ z| ≤ 1) (u : Fin I → ℝ) (x : Fin N → ℝ) (i : Fin N)
    {uBound : ℝ} (hu : |∑ k : Fin I, B i k * u k| ≤ uBound) :
    |∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i| ≤
      matInfNorm J + uBound + |bx i| := by
  have hJ : |∑ k : Fin N, J i k * φ (x k)| ≤ matInfNorm J :=
    abs_sum_J_phi_le J φ hφ x i
  have h1 := abs_add_le (∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k) (bx i)
  have h2 := abs_add_le (∑ k : Fin N, J i k * φ (x k)) (∑ k : Fin I, B i k * u k)
  linarith

private lemma abs_Bu_le_vecInfNorm {N I : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin I) ℝ) (u : Fin I → ℝ) (i : Fin N) :
    |∑ k : Fin I, B i k * u k| ≤ vecInfNorm (fun j => ∑ k : Fin I, B j k * u k) :=
  Finset.le_sup' (fun j : Fin N => |∑ k : Fin I, B j k * u k|) (Finset.mem_univ i)

/-! ### Target 1: Continuous-Time RNN Invariant Box & Forward Trapping -/

theorem solution_rnn_invariant_box : TargetRNNInvariantBox := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun z => ⟨abs_tanh_lt_one z, hasDerivAt_tanh' z⟩,
            tanh_lipschitz, rectTanh_bounds, rectTanh_lipschitz⟩
  · intro N I _ τ J B bx φ u x i hτ hφ
    have hF : |∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i| ≤
        invariantBoxBound J B bx u i :=
      abs_forcing_le J B bx φ hφ u x i (abs_Bu_le_vecInfNorm B u i)
    have hF_le := abs_le.mp hF
    have hτinv : 0 < 1 / τ := div_pos zero_lt_one hτ
    constructor
    · intro hx
      unfold rnnRHS
      have hinner : -x i + ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i ≤ 0 := by
        linarith [hF_le.2]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hτinv) hinner
    · intro hx
      unfold rnnRHS
      have hinner : 0 ≤ -x i + ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i := by
        linarith [hF_le.1]
      exact mul_nonneg (le_of_lt hτinv) hinner
  · intro N I _ τ uBound J B bx φ u x hτ _huBound hφ hu hx
    have htrap : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
        |x t i| ≤ Real.exp (-t / τ) * |x 0 i| +
          (1 - Real.exp (-t / τ)) * (matInfNorm J + uBound + |bx i|) := by
      intro t ht i
      set M : ℝ := matInfNorm J + uBound + |bx i|
      have hexp_deriv : ∀ s : ℝ,
          HasDerivAt (fun r => Real.exp (r / τ)) (Real.exp (s / τ) * (1 / τ)) s := by
        intro s
        have hlin : HasDerivAt (fun r : ℝ => r / τ) (1 / τ) s :=
          (hasDerivAt_id s).div_const τ
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (s / τ)).comp s hlin
      have hhi_mono : MonotoneOn (fun s => Real.exp (s / τ) * (M - x s i)) (Set.Ici 0) := by
        apply monotoneOn_Ici_zero_of_hasDerivAt (f' := fun s =>
          Real.exp (s / τ) * (1 / τ) * (M - x s i) +
            Real.exp (s / τ) * (0 - rnnRHS τ J B bx φ (u s) (x s) i))
        · intro s hs
          exact (hexp_deriv s).mul ((hasDerivAt_const s M).sub (hx s hs i))
        · intro s hs
          have hF := abs_le.mp (abs_forcing_le J B bx φ hφ (u s) (x s) i (hu s hs i))
          have hrew :
              Real.exp (s / τ) * (1 / τ) * (M - x s i) +
                Real.exp (s / τ) * (0 - rnnRHS τ J B bx φ (u s) (x s) i) =
              Real.exp (s / τ) * (1 / τ) *
                (M - (∑ k : Fin N, J i k * φ (x s k) + ∑ k : Fin I, B i k * u s k + bx i)) := by
            unfold rnnRHS
            ring
          rw [hrew]
          exact mul_nonneg
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (div_pos zero_lt_one hτ)))
            (by linarith [hF.2])
      have hlo_mono : MonotoneOn (fun s => Real.exp (s / τ) * (M + x s i)) (Set.Ici 0) := by
        apply monotoneOn_Ici_zero_of_hasDerivAt (f' := fun s =>
          Real.exp (s / τ) * (1 / τ) * (M + x s i) +
            Real.exp (s / τ) * (0 + rnnRHS τ J B bx φ (u s) (x s) i))
        · intro s hs
          exact (hexp_deriv s).mul ((hasDerivAt_const s M).add (hx s hs i))
        · intro s hs
          have hF := abs_le.mp (abs_forcing_le J B bx φ hφ (u s) (x s) i (hu s hs i))
          have hrew :
              Real.exp (s / τ) * (1 / τ) * (M + x s i) +
                Real.exp (s / τ) * (0 + rnnRHS τ J B bx φ (u s) (x s) i) =
              Real.exp (s / τ) * (1 / τ) *
                (M + (∑ k : Fin N, J i k * φ (x s k) + ∑ k : Fin I, B i k * u s k + bx i)) := by
            unfold rnnRHS
            ring
          rw [hrew]
          exact mul_nonneg
            (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (div_pos zero_lt_one hτ)))
            (by linarith [hF.1])
      have hhi0 : M - x 0 i ≤ Real.exp (t / τ) * (M - x t i) := by
        have h := hhi_mono (le_refl (0 : ℝ)) ht ht
        simpa using h
      have hlo0 : M + x 0 i ≤ Real.exp (t / τ) * (M + x t i) := by
        have h := hlo_mono (le_refl (0 : ℝ)) ht ht
        simpa using h
      have hexp_neg_pos : 0 < Real.exp (-t / τ) := Real.exp_pos _
      have hexp_cancel : Real.exp (-t / τ) * Real.exp (t / τ) = 1 := by
        rw [← Real.exp_add]
        have h0 : -t / τ + t / τ = 0 := by ring
        rw [h0, Real.exp_zero]
      have hhi1 : Real.exp (-t / τ) * (M - x 0 i) ≤ M - x t i := by
        have hmul := mul_le_mul_of_nonneg_left hhi0 (le_of_lt hexp_neg_pos)
        calc Real.exp (-t / τ) * (M - x 0 i)
            ≤ Real.exp (-t / τ) * (Real.exp (t / τ) * (M - x t i)) := hmul
          _ = (Real.exp (-t / τ) * Real.exp (t / τ)) * (M - x t i) := by ring
          _ = M - x t i := by rw [hexp_cancel, one_mul]
      have hlo1 : Real.exp (-t / τ) * (M + x 0 i) ≤ M + x t i := by
        have hmul := mul_le_mul_of_nonneg_left hlo0 (le_of_lt hexp_neg_pos)
        calc Real.exp (-t / τ) * (M + x 0 i)
            ≤ Real.exp (-t / τ) * (Real.exp (t / τ) * (M + x t i)) := hmul
          _ = (Real.exp (-t / τ) * Real.exp (t / τ)) * (M + x t i) := by ring
          _ = M + x t i := by rw [hexp_cancel, one_mul]
      have hx0_abs : -|x 0 i| ≤ x 0 i ∧ x 0 i ≤ |x 0 i| := abs_le.mp (le_refl |x 0 i|)
      have hmul_hi : Real.exp (-t / τ) * x 0 i ≤ Real.exp (-t / τ) * |x 0 i| :=
        mul_le_mul_of_nonneg_left hx0_abs.2 (le_of_lt hexp_neg_pos)
      have hmul_lo : -(Real.exp (-t / τ) * |x 0 i|) ≤ Real.exp (-t / τ) * x 0 i := by
        have := mul_le_mul_of_nonneg_left hx0_abs.1 (le_of_lt hexp_neg_pos)
        linarith
      rw [abs_le]
      constructor <;> linarith
    refine ⟨htrap, ?_⟩
    intro hx0 t ht i
    have h1 := htrap t ht i
    have hexp_nn : 0 ≤ Real.exp (-t / τ) := le_of_lt (Real.exp_pos _)
    have hmul : Real.exp (-t / τ) * |x 0 i| ≤
        Real.exp (-t / τ) * (matInfNorm J + uBound + |bx i|) :=
      mul_le_mul_of_nonneg_left (hx0 i) hexp_nn
    linarith
  · intro N I _ τ Δt J B bx φ u x hτ hφ
    constructor
    · intro heq i
      have h0 := heq i
      unfold rnnRHS at h0
      have hτne : (1 / τ : ℝ) ≠ 0 := ne_of_gt (div_pos zero_lt_one hτ)
      have hinner : -x i + ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i = 0 :=
        (mul_eq_zero.mp h0).resolve_left hτne
      have hx_eq : x i = ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i := by
        linarith
      rw [hx_eq]
      exact abs_forcing_le J B bx φ hφ u x i (abs_Bu_le_vecInfNorm B u i)
    · intro hΔt0 hΔtτ hx i
      set M : ℝ := invariantBoxBound J B bx u i
      set F : ℝ := ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i
      have hF : |F| ≤ M := abs_forcing_le J B bx φ hφ u x i (abs_Bu_le_vecInfNorm B u i)
      have hrew : rnnEulerStep τ Δt J B bx φ u x i = (1 - Δt / τ) * x i + (Δt / τ) * F := by
        unfold rnnEulerStep rnnRHS
        ring
      rw [hrew]
      have hb0 : 0 ≤ Δt / τ := div_nonneg hΔt0 (le_of_lt hτ)
      have ha0 : 0 ≤ 1 - Δt / τ := by
        have hle : Δt / τ ≤ 1 := (div_le_one hτ).mpr hΔtτ
        linarith
      calc |(1 - Δt / τ) * x i + (Δt / τ) * F|
          ≤ |(1 - Δt / τ) * x i| + |(Δt / τ) * F| := abs_add_le _ _
        _ = (1 - Δt / τ) * |x i| + (Δt / τ) * |F| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
        _ ≤ (1 - Δt / τ) * M + (Δt / τ) * M :=
            add_le_add (mul_le_mul_of_nonneg_left (hx i) ha0)
              (mul_le_mul_of_nonneg_left hF hb0)
        _ = M := by ring

/-! ### Helper Lemmas: Operator-Norm Contraction & Frobenius Bound -/

private lemma sqNorm_nonneg {N : ℕ} (v : Fin N → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frob_controls_opNorm {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (g : ℝ)
    (_hg : 0 ≤ g) (hfrob : frobSq J ≤ g ^ 2) : OpNormLe J g := by
  intro v
  unfold sqNorm
  have hrow : ∀ i : Fin N,
      (∑ k : Fin N, J i k * v k) ^ 2 ≤ (∑ k : Fin N, (J i k) ^ 2) * (∑ k : Fin N, (v k) ^ 2) :=
    fun i => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => J i k) v
  calc ∑ i : Fin N, (∑ k : Fin N, J i k * v k) ^ 2
      ≤ ∑ i : Fin N, (∑ k : Fin N, (J i k) ^ 2) * (∑ k : Fin N, (v k) ^ 2) :=
        Finset.sum_le_sum fun i _ => hrow i
    _ = frobSq J * ∑ k : Fin N, (v k) ^ 2 := by
        unfold frobSq
        rw [← Finset.sum_mul]
    _ ≤ g ^ 2 * ∑ k : Fin N, (v k) ^ 2 :=
        mul_le_mul_of_nonneg_right hfrob (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma two_inner_le_of_opNormLe {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (g : ℝ)
    (hg : 0 ≤ g) (hJ : OpNormLe J g) (Δ d : Fin N → ℝ) (hd : sqNorm d ≤ sqNorm Δ) :
    2 * ∑ i : Fin N, Δ i * (∑ k : Fin N, J i k * d k) ≤ 2 * g * sqNorm Δ := by
  set w : Fin N → ℝ := fun i => ∑ k : Fin N, J i k * d k
  have hw : sqNorm w ≤ g ^ 2 * sqNorm d := hJ d
  rcases eq_or_lt_of_le hg with rfl | hg_pos
  · have hw0 : sqNorm w = 0 := by
      have h1 : sqNorm w ≤ 0 := by simpa using hw
      exact le_antisymm h1 (sqNorm_nonneg w)
    have hwi : ∀ i : Fin N, w i = 0 := by
      intro i
      have hsq0 : (w i) ^ 2 = 0 := by
        have hmem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (w j))).mp hw0 i hmem
      exact sq_eq_zero_iff.mp hsq0
    have hzero : ∑ i : Fin N, Δ i * (∑ k : Fin N, J i k * d k) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        change Δ i * w i = 0
        rw [hwi i, mul_zero]
    rw [hzero]
    simp
  · have hpt : ∀ i : Fin N, 2 * (Δ i * w i) ≤ g * (Δ i) ^ 2 + g⁻¹ * (w i) ^ 2 := by
      intro i
      have hsq : 0 ≤ (g * Δ i - w i) ^ 2 / g := div_nonneg (sq_nonneg _) (le_of_lt hg_pos)
      have hrew : (g * Δ i - w i) ^ 2 / g = g * (Δ i) ^ 2 + g⁻¹ * (w i) ^ 2 - 2 * (Δ i * w i) := by
        have hgne : g ≠ 0 := ne_of_gt hg_pos
        field_simp [hgne]
        ring
      linarith
    have hsum : 2 * ∑ i : Fin N, Δ i * w i ≤ g * sqNorm Δ + g⁻¹ * sqNorm w := by
      unfold sqNorm
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => hpt i
    have hinv_nn : 0 ≤ g⁻¹ := inv_nonneg.mpr (le_of_lt hg_pos)
    have hw_term : g⁻¹ * sqNorm w ≤ g * sqNorm d := by
      have h1 := mul_le_mul_of_nonneg_left hw hinv_nn
      have h2 : g⁻¹ * (g ^ 2 * sqNorm d) = g * sqNorm d := by
        have hgne : g ≠ 0 := ne_of_gt hg_pos
        field_simp [hgne]
      linarith
    have hd_term : g * sqNorm d ≤ g * sqNorm Δ := mul_le_mul_of_nonneg_left hd (le_of_lt hg_pos)
    linarith

private lemma sqNorm_lipschitz_le {N : ℕ} (φ : ℝ → ℝ)
    (hφ : ∀ a b : ℝ, |φ a - φ b| ≤ |a - b|) (x y : Fin N → ℝ) :
    sqNorm (fun k => φ (x k) - φ (y k)) ≤ sqNorm (fun k => x k - y k) := by
  unfold sqNorm
  apply Finset.sum_le_sum
  intro k _
  have habs := hφ (x k) (y k)
  have hsq : |φ (x k) - φ (y k)| ^ 2 ≤ |x k - y k| ^ 2 := by
    nlinarith [abs_nonneg (φ (x k) - φ (y k)), abs_nonneg (x k - y k)]
  simpa [sq_abs] using hsq

private lemma hasDerivAt_sqNorm {N : ℕ} {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {t : ℝ}
    (hv : ∀ i : Fin N, HasDerivAt (fun s => v s i) (v' i) t) :
    HasDerivAt (fun s => sqNorm (v s)) (∑ i : Fin N, 2 * v t i * v' i) t := by
  have hfun : (fun s => sqNorm (v s)) = fun s => ∑ i : Fin N, v s i * v s i := by
    funext s
    unfold sqNorm
    simp_rw [sq]
  rw [hfun]
  refine HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun i s => v s i * v s i) (A' := fun i => 2 * v t i * v' i) (x := t) fun i _ => ?_
  have hmul : HasDerivAt (fun s => v s i * v s i) (v' i * v t i + v t i * v' i) t :=
    (hv i).mul (hv i)
  have hval : v' i * v t i + v t i * v' i = 2 * v t i * v' i := by ring
  rwa [hval] at hmul

/-! ### Target 2: Contraction Stability for `‖J‖_2 ≤ g < 1` (`g < 1` Decay Theorem) -/

theorem solution_contraction_stability : TargetContractionStability := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N J g hg hfrob
    exact frob_controls_opNorm J g hg hfrob
  · intro N I τ g J B bx φ u x y hτ hg hg1 hJ hφ hx hy t ht
    set c : ℝ := 2 * (1 - g) / τ
    set Δ : ℝ → Fin N → ℝ := fun s i => x s i - y s i
    have hE_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt (fun r => sqNorm (Δ r))
          (∑ i : Fin N, 2 * Δ s i *
            (rnnRHS τ J B bx φ (u s) (x s) i - rnnRHS τ J B bx φ (u s) (y s) i)) s := by
      intro s hs
      exact hasDerivAt_sqNorm (v := Δ) (fun i => (hx s hs i).sub (hy s hs i))
    have hexp_deriv : ∀ s : ℝ,
        HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * s) * c) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ => c * r) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * s)).comp s hlin
    have hG_anti : AntitoneOn (fun s => Real.exp (c * s) * sqNorm (Δ s)) (Set.Ici 0) := by
      apply antitoneOn_Ici_zero_of_hasDerivAt (f' := fun s =>
        Real.exp (c * s) * c * sqNorm (Δ s) +
          Real.exp (c * s) * ∑ i : Fin N, 2 * Δ s i *
            (rnnRHS τ J B bx φ (u s) (x s) i - rnnRHS τ J B bx φ (u s) (y s) i))
      · intro s hs
        exact (hexp_deriv s).mul (hE_deriv s hs)
      · intro s _hs
        set d : Fin N → ℝ := fun k => φ (x s k) - φ (y s k)
        have hdiff_eq : ∀ i : Fin N,
            rnnRHS τ J B bx φ (u s) (x s) i - rnnRHS τ J B bx φ (u s) (y s) i =
              (1 / τ) * (-Δ s i + ∑ k : Fin N, J i k * d k) := by
          intro i
          unfold rnnRHS
          have hsum_sub :
              ∑ k : Fin N, J i k * φ (x s k) - ∑ k : Fin N, J i k * φ (y s k) =
                ∑ k : Fin N, J i k * d k := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [d]; ring
          dsimp [Δ]
          rw [← hsum_sub]
          ring
        have hsum_eq :
            ∑ i : Fin N, 2 * Δ s i *
              (rnnRHS τ J B bx φ (u s) (x s) i - rnnRHS τ J B bx φ (u s) (y s) i) =
            (1 / τ) * (-2 * sqNorm (Δ s) + 2 * ∑ i : Fin N, Δ s i * (∑ k : Fin N, J i k * d k)) := by
          simp_rw [hdiff_eq]
          unfold sqNorm
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        have hd_le : sqNorm d ≤ sqNorm (Δ s) := sqNorm_lipschitz_le φ hφ (x s) (y s)
        have hinner := two_inner_le_of_opNormLe J g hg hJ (Δ s) d hd_le
        have hE'_le :
            ∑ i : Fin N, 2 * Δ s i *
              (rnnRHS τ J B bx φ (u s) (x s) i - rnnRHS τ J B bx φ (u s) (y s) i) ≤
            -(c * sqNorm (Δ s)) := by
          rw [hsum_eq]
          have hτinv : 0 ≤ 1 / τ := le_of_lt (div_pos zero_lt_one hτ)
          have h1 : -2 * sqNorm (Δ s) + 2 * ∑ i : Fin N, Δ s i * (∑ k : Fin N, J i k * d k) ≤
              -2 * (1 - g) * sqNorm (Δ s) := by linarith
          have h2 := mul_le_mul_of_nonneg_left h1 hτinv
          have h3 : (1 / τ) * (-2 * (1 - g) * sqNorm (Δ s)) = -(c * sqNorm (Δ s)) := by
            dsimp [c]; ring
          linarith
        have hexp_nn : 0 ≤ Real.exp (c * s) := le_of_lt (Real.exp_pos _)
        have h4 := mul_le_mul_of_nonneg_left hE'_le hexp_nn
        linarith
    have hG0 : Real.exp (c * t) * sqNorm (Δ t) ≤ sqNorm (Δ 0) := by
      have h := hG_anti (le_refl (0 : ℝ)) ht ht
      simpa using h
    have hexp_neg : 0 < Real.exp (-2 * (1 - g) * t / τ) := Real.exp_pos _
    have hcancel : Real.exp (-2 * (1 - g) * t / τ) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add]
      have h0 : -2 * (1 - g) * t / τ + c * t = 0 := by
        dsimp [c]; ring
      rw [h0, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hG0 (le_of_lt hexp_neg)
    calc sqNorm (Δ t)
        = (Real.exp (-2 * (1 - g) * t / τ) * Real.exp (c * t)) * sqNorm (Δ t) := by
            rw [hcancel, one_mul]
      _ = Real.exp (-2 * (1 - g) * t / τ) * (Real.exp (c * t) * sqNorm (Δ t)) := by ring
      _ ≤ Real.exp (-2 * (1 - g) * t / τ) * sqNorm (Δ 0) := hmul
  · intro N I τ g J B bx φ u x y hτ hg hg1 hJ hφ hx hy
    set Δ : Fin N → ℝ := fun i => x i - y i
    set d : Fin N → ℝ := fun k => φ (x k) - φ (y k)
    have hΔ_eq : ∀ i : Fin N, Δ i = ∑ k : Fin N, J i k * d k := by
      intro i
      have h0x := hx i
      have h0y := hy i
      unfold rnnRHS at h0x h0y
      have hτne : (1 / τ : ℝ) ≠ 0 := ne_of_gt (div_pos zero_lt_one hτ)
      have hx' := (mul_eq_zero.mp h0x).resolve_left hτne
      have hy' := (mul_eq_zero.mp h0y).resolve_left hτne
      have hsub :
          ∑ k : Fin N, J i k * φ (x k) - ∑ k : Fin N, J i k * φ (y k) =
            ∑ k : Fin N, J i k * d k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [d]; ring
      dsimp [Δ]
      linarith
    have hsq_le : sqNorm Δ ≤ g ^ 2 * sqNorm Δ := by
      have h1 : sqNorm Δ = sqNorm (fun i => ∑ k : Fin N, J i k * d k) := by
        unfold sqNorm
        exact Finset.sum_congr rfl fun i _ => by rw [hΔ_eq i]
      have h2 : sqNorm (fun i => ∑ k : Fin N, J i k * d k) ≤ g ^ 2 * sqNorm d := hJ d
      have h3 : sqNorm d ≤ sqNorm Δ := sqNorm_lipschitz_le φ hφ x y
      have h4 : g ^ 2 * sqNorm d ≤ g ^ 2 * sqNorm Δ :=
        mul_le_mul_of_nonneg_left h3 (sq_nonneg g)
      linarith
    have hg2 : g ^ 2 < 1 := by nlinarith
    have hsq0 : sqNorm Δ = 0 := by
      have hnn := sqNorm_nonneg Δ
      nlinarith
    funext i
    have hsq_i : (Δ i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (Δ j))).mp hsq0 i (Finset.mem_univ i)
    have hΔi : x i - y i = 0 := sq_eq_zero_iff.mp hsq_i
    linarith
  · intro N τ g Mrec δx hτ hg hg1 hM hδ
    constructor
    · intro t ht
      set c : ℝ := 2 * (1 - g) / τ
      have hE_deriv : ∀ s : ℝ, 0 ≤ s →
          HasDerivAt (fun r => sqNorm (δx r))
            (∑ i : Fin N, 2 * δx s i *
              ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k))) s :=
        fun s hs => hasDerivAt_sqNorm (hδ s hs)
      have hexp_deriv : ∀ s : ℝ,
          HasDerivAt (fun r => Real.exp (c * r)) (Real.exp (c * s) * c) s := by
        intro s
        have hlin : HasDerivAt (fun r : ℝ => c * r) c s := by
          simpa using (hasDerivAt_id s).const_mul c
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (c * s)).comp s hlin
      have hG_anti : AntitoneOn (fun s => Real.exp (c * s) * sqNorm (δx s)) (Set.Ici 0) := by
        apply antitoneOn_Ici_zero_of_hasDerivAt (f' := fun s =>
          Real.exp (c * s) * c * sqNorm (δx s) +
            Real.exp (c * s) * ∑ i : Fin N, 2 * δx s i *
              ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k)))
        · intro s hs
          exact (hexp_deriv s).mul (hE_deriv s hs)
        · intro s _hs
          have hsum_eq :
              ∑ i : Fin N, 2 * δx s i * ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k)) =
              (1 / τ) * (-2 * sqNorm (δx s) +
                2 * ∑ i : Fin N, δx s i * (∑ k : Fin N, Mrec i k * δx s k)) := by
            unfold sqNorm
            rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            ring
          have hinner := two_inner_le_of_opNormLe Mrec g hg hM (δx s) (δx s) (le_refl _)
          have hE'_le :
              ∑ i : Fin N, 2 * δx s i * ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k)) ≤
              -(c * sqNorm (δx s)) := by
            rw [hsum_eq]
            have hτinv : 0 ≤ 1 / τ := le_of_lt (div_pos zero_lt_one hτ)
            have h1 : -2 * sqNorm (δx s) +
                2 * ∑ i : Fin N, δx s i * (∑ k : Fin N, Mrec i k * δx s k) ≤
                -2 * (1 - g) * sqNorm (δx s) := by linarith
            have h2 := mul_le_mul_of_nonneg_left h1 hτinv
            have h3 : (1 / τ) * (-2 * (1 - g) * sqNorm (δx s)) = -(c * sqNorm (δx s)) := by
              dsimp [c]; ring
            linarith
          have hexp_nn : 0 ≤ Real.exp (c * s) := le_of_lt (Real.exp_pos _)
          have h4 := mul_le_mul_of_nonneg_left hE'_le hexp_nn
          linarith
      have hG0 : Real.exp (c * t) * sqNorm (δx t) ≤ sqNorm (δx 0) := by
        have h := hG_anti (le_refl (0 : ℝ)) ht ht
        simpa using h
      have hexp_neg : 0 < Real.exp (-2 * (1 - g) * t / τ) := Real.exp_pos _
      have hcancel : Real.exp (-2 * (1 - g) * t / τ) * Real.exp (c * t) = 1 := by
        rw [← Real.exp_add]
        have h0 : -2 * (1 - g) * t / τ + c * t = 0 := by
          dsimp [c]; ring
        rw [h0, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_left hG0 (le_of_lt hexp_neg)
      calc sqNorm (δx t)
          = (Real.exp (-2 * (1 - g) * t / τ) * Real.exp (c * t)) * sqNorm (δx t) := by
              rw [hcancel, one_mul]
        _ = Real.exp (-2 * (1 - g) * t / τ) * (Real.exp (c * t) * sqNorm (δx t)) := by ring
        _ ≤ Real.exp (-2 * (1 - g) * t / τ) * sqNorm (δx 0) := hmul
    · intro hM0 t ht
      set c0 : ℝ := 2 / τ
      have hH_deriv : ∀ s : ℝ, 0 ≤ s →
          HasDerivAt (fun r => Real.exp (c0 * r) * sqNorm (δx r)) 0 s := by
        intro s hs
        have hE_d : HasDerivAt (fun r => sqNorm (δx r))
            (∑ i : Fin N, 2 * δx s i *
              ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k))) s :=
          hasDerivAt_sqNorm (hδ s hs)
        have hexp_d : HasDerivAt (fun r => Real.exp (c0 * r)) (Real.exp (c0 * s) * c0) s := by
          have hlin : HasDerivAt (fun r : ℝ => c0 * r) c0 s := by
            simpa using (hasDerivAt_id s).const_mul c0
          simpa [Function.comp_def] using (Real.hasDerivAt_exp (c0 * s)).comp s hlin
        have hprod := hexp_d.mul hE_d
        have hzero :
            Real.exp (c0 * s) * c0 * sqNorm (δx s) +
              Real.exp (c0 * s) * ∑ i : Fin N, 2 * δx s i *
                ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k)) = 0 := by
          have hsum0 :
              ∑ i : Fin N, 2 * δx s i * ((1 / τ) * (-δx s i + ∑ k : Fin N, Mrec i k * δx s k)) =
              -(c0 * sqNorm (δx s)) := by
            unfold sqNorm
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hmk : ∑ k : Fin N, Mrec i k * δx s k = 0 :=
              Finset.sum_eq_zero fun k _ => by simp [hM0 i k]
            rw [hmk]
            dsimp [c0]; ring
          rw [hsum0]
          ring
        rwa [hzero] at hprod
      have hmono : MonotoneOn (fun s => Real.exp (c0 * s) * sqNorm (δx s)) (Set.Ici 0) :=
        monotoneOn_Ici_zero_of_hasDerivAt hH_deriv (fun _ _ => le_refl 0)
      have hanti : AntitoneOn (fun s => Real.exp (c0 * s) * sqNorm (δx s)) (Set.Ici 0) :=
        antitoneOn_Ici_zero_of_hasDerivAt hH_deriv (fun _ _ => le_refl 0)
      have hHeq : Real.exp (c0 * t) * sqNorm (δx t) = sqNorm (δx 0) := by
        have h1 : sqNorm (δx 0) ≤ Real.exp (c0 * t) * sqNorm (δx t) := by
          simpa using hmono (le_refl (0 : ℝ)) ht ht
        have h2 : Real.exp (c0 * t) * sqNorm (δx t) ≤ sqNorm (δx 0) := by
          simpa using hanti (le_refl (0 : ℝ)) ht ht
        linarith
      have hcancel : Real.exp (-2 * t / τ) * Real.exp (c0 * t) = 1 := by
        rw [← Real.exp_add]
        have h0 : -2 * t / τ + c0 * t = 0 := by dsimp [c0]; ring
        rw [h0, Real.exp_zero]
      calc sqNorm (δx t)
          = (Real.exp (-2 * t / τ) * Real.exp (c0 * t)) * sqNorm (δx t) := by
              rw [hcancel, one_mul]
        _ = Real.exp (-2 * t / τ) * (Real.exp (c0 * t) * sqNorm (δx t)) := by ring
        _ = Real.exp (-2 * t / τ) * sqNorm (δx 0) := by rw [hHeq]
  · intro N I τ Δt g J B bx φ u x y hτ hΔt0 hΔtτ hg hg1 hJ hφ
    set a : ℝ := 1 - Δt / τ
    set b : ℝ := Δt / τ
    set Δ : Fin N → ℝ := fun i => x i - y i
    set d : Fin N → ℝ := fun k => φ (x k) - φ (y k)
    set w : Fin N → ℝ := fun i => ∑ k : Fin N, J i k * d k
    have hb_pos : 0 < b := div_pos hΔt0 hτ
    have hb_le1 : b ≤ 1 := (div_le_one hτ).mpr hΔtτ
    have ha_nn : 0 ≤ a := by dsimp [a, b]; linarith
    have hstep_eq : ∀ i : Fin N,
        rnnEulerStep τ Δt J B bx φ u x i - rnnEulerStep τ Δt J B bx φ u y i =
          a * Δ i + b * w i := by
      intro i
      unfold rnnEulerStep rnnRHS
      have hsub :
          ∑ k : Fin N, J i k * φ (x k) - ∑ k : Fin N, J i k * φ (y k) = w i := by
        dsimp [w, d]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      dsimp [a, b, Δ]
      have hτne : τ ≠ 0 := ne_of_gt hτ
      field_simp [hτne]
      nlinarith [hsub]
    have hexpand :
        sqNorm (fun i => rnnEulerStep τ Δt J B bx φ u x i - rnnEulerStep τ Δt J B bx φ u y i) =
        a ^ 2 * sqNorm Δ + a * b * (2 * ∑ i : Fin N, Δ i * w i) + b ^ 2 * sqNorm w := by
      unfold sqNorm
      simp_rw [hstep_eq]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hd_le : sqNorm d ≤ sqNorm Δ := sqNorm_lipschitz_le φ hφ x y
    have hinner := two_inner_le_of_opNormLe J g hg hJ Δ d hd_le
    have hw_le : sqNorm w ≤ g ^ 2 * sqNorm Δ :=
      le_trans (hJ d) (mul_le_mul_of_nonneg_left hd_le (sq_nonneg g))
    have hab_nn : 0 ≤ a * b := mul_nonneg ha_nn (le_of_lt hb_pos)
    have hterm1 : a * b * (2 * ∑ i : Fin N, Δ i * w i) ≤ a * b * (2 * g * sqNorm Δ) :=
      mul_le_mul_of_nonneg_left hinner hab_nn
    have hterm2 : b ^ 2 * sqNorm w ≤ b ^ 2 * (g ^ 2 * sqNorm Δ) :=
      mul_le_mul_of_nonneg_left hw_le (sq_nonneg b)
    have hfactor : a + b * g = 1 - (Δt / τ) * (1 - g) := by
      dsimp [a, b]; ring
    constructor
    · rw [hexpand]
      have hcomb :
          a ^ 2 * sqNorm Δ + a * b * (2 * g * sqNorm Δ) + b ^ 2 * (g ^ 2 * sqNorm Δ) =
            (1 - (Δt / τ) * (1 - g)) ^ 2 * sqNorm Δ := by
        rw [← hfactor]; ring
      linarith
    · have h0 : 0 ≤ 1 - (Δt / τ) * (1 - g) := by
        rw [← hfactor]
        exact add_nonneg ha_nn (mul_nonneg (le_of_lt hb_pos) hg)
      have h1 : 1 - (Δt / τ) * (1 - g) < 1 := by
        have hpos : 0 < (Δt / τ) * (1 - g) := mul_pos hb_pos (by linarith)
        linarith
      nlinarith

/-! ### Helper Lemmas: Regularized Loss Strong Convexity & Jacobian Derivative -/

private lemma frobSq_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma emgError_nonneg {C M N S : ℕ} {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt)
    (W : Matrix (Fin M) (Fin N) ℝ) (bz : Fin M → ℝ)
    (r : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ) :
    0 ≤ emgError T Δt W bz r emg := by
  unfold emgError
  have hpref : 0 ≤ 1 / ((C : ℝ) * (M : ℝ) * T) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg M)) (le_of_lt hT))
  refine mul_nonneg hpref (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt))

private lemma regFR_nonneg {C N S : ℕ} {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt)
    (r : Fin C → Fin S → Fin N → ℝ) : 0 ≤ regFR T Δt r := by
  unfold regFR
  have hpref : 0 ≤ 1 / ((C : ℝ) * (N : ℝ) * T) :=
    div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg N)) (le_of_lt hT))
  refine mul_nonneg hpref (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt))

private lemma regJ_nonneg {C N S : ℕ} {T Δt : ℝ} (hT : 0 < T) (hΔt : 0 < Δt)
    (J : Matrix (Fin N) (Fin N) ℝ) (r' : Fin C → Fin S → Fin N → ℝ) : 0 ≤ regJ T Δt J r' := by
  unfold regJ jacFrobSq
  have hpref : 0 ≤ 1 / ((C : ℝ) * T) :=
    div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg C) (le_of_lt hT))
  refine mul_nonneg hpref (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hΔt))

private lemma totalRegLoss_convex_identity {C M N I S : ℕ} (T Δt α β γ t : ℝ)
    (B : Matrix (Fin N) (Fin I) ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (W1 W2 : Matrix (Fin M) (Fin N) ℝ) (bz1 bz2 : Fin M → ℝ)
    (r r' : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ) :
    totalRegLoss T Δt α β γ B J
      (fun m k => t * W1 m k + (1 - t) * W2 m k)
      (fun m => t * bz1 m + (1 - t) * bz2 m) r r' emg =
    t * totalRegLoss T Δt α β γ B J W1 bz1 r r' emg +
    (1 - t) * totalRegLoss T Δt α β γ B J W2 bz2 r r' emg -
    t * (1 - t) *
      ((1 / ((C : ℝ) * (M : ℝ) * T)) *
        ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt) -
    α * t * (1 - t) * frobSq (fun m k => W1 m k - W2 m k) := by
  have hE :
      emgError T Δt (fun m k => t * W1 m k + (1 - t) * W2 m k)
        (fun m => t * bz1 m + (1 - t) * bz2 m) r emg =
      t * emgError T Δt W1 bz1 r emg + (1 - t) * emgError T Δt W2 bz2 r emg -
      t * (1 - t) *
        ((1 / ((C : ℝ) * (M : ℝ) * T)) *
          ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
            (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt) := by
    unfold emgError
    have hterm : ∀ (c : Fin C) (m : Fin M) (s : Fin S),
        (emgReadout (fun m k => t * W1 m k + (1 - t) * W2 m k)
          (fun m => t * bz1 m + (1 - t) * bz2 m) (r c s) m - emg c s m) ^ 2 * Δt =
        t * ((emgReadout W1 bz1 (r c s) m - emg c s m) ^ 2 * Δt) +
        (1 - t) * ((emgReadout W2 bz2 (r c s) m - emg c s m) ^ 2 * Δt) -
        t * (1 - t) *
          ((emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt) := by
      intro c m s
      have haff :
          emgReadout (fun m k => t * W1 m k + (1 - t) * W2 m k)
            (fun m => t * bz1 m + (1 - t) * bz2 m) (r c s) m - emg c s m =
          t * (emgReadout W1 bz1 (r c s) m - emg c s m) +
          (1 - t) * (emgReadout W2 bz2 (r c s) m - emg c s m) := by
        unfold emgReadout
        have hsum :
            ∑ k : Fin N, (t * W1 m k + (1 - t) * W2 m k) * r c s k =
            t * ∑ k : Fin N, W1 m k * r c s k + (1 - t) * ∑ k : Fin N, W2 m k * r c s k := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hsum]; ring
      have hdiff :
          emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m =
          (emgReadout W1 bz1 (r c s) m - emg c s m) -
          (emgReadout W2 bz2 (r c s) m - emg c s m) := by
        unfold emgReadout
        have hsum :
            ∑ k : Fin N, (W1 m k - W2 m k) * r c s k =
            ∑ k : Fin N, W1 m k * r c s k - ∑ k : Fin N, W2 m k * r c s k := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hsum]; ring
      rw [haff, hdiff]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hW :
      frobSq (fun m k => t * W1 m k + (1 - t) * W2 m k) =
      t * frobSq W1 + (1 - t) * frobSq W2 -
      t * (1 - t) * frobSq (fun m k => W1 m k - W2 m k) := by
    unfold frobSq
    have hpt : ∀ (m : Fin M) (k : Fin N),
        (t * W1 m k + (1 - t) * W2 m k) ^ 2 =
        t * (W1 m k) ^ 2 + (1 - t) * (W2 m k) ^ 2 - t * (1 - t) * (W1 m k - W2 m k) ^ 2 := by
      intro m k; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold totalRegLoss regL2
  rw [hE, hW]
  ring

private lemma hasDerivAt_jacFrobSq_updateEntry {N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) (r' : Fin N → ℝ) (k0 l0 : Fin N) :
    HasDerivAt (fun v => jacFrobSq (updateEntry J k0 l0 v) r')
      (2 * J k0 l0 * (r' l0) ^ 2) (J k0 l0) := by
  have hfun :
      (fun v => jacFrobSq (updateEntry J k0 l0 v) r') =
        fun v => ∑ k : Fin N, ∑ l : Fin N, (updateEntry J k0 l0 v k l * r' l) ^ 2 := rfl
  rw [hfun]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun k v => ∑ l : Fin N, (updateEntry J k0 l0 v k l * r' l) ^ 2)
    (A' := fun k => ∑ l : Fin N, if k = k0 ∧ l = l0 then 2 * J k0 l0 * (r' l0) ^ 2 else 0)
    (x := J k0 l0)
    (fun k _ =>
      HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin N)))
        (A := fun l v => (updateEntry J k0 l0 v k l * r' l) ^ 2)
        (A' := fun l => if k = k0 ∧ l = l0 then 2 * J k0 l0 * (r' l0) ^ 2 else 0)
        (x := J k0 l0)
        (fun l _ => by
          by_cases hkl : k = k0 ∧ l = l0
          · rcases hkl with ⟨rfl, rfl⟩
            have hsimp : (fun v => (updateEntry J k l v k l * r' l) ^ 2) =
                fun v => (v * r' l) * (v * r' l) := by
              funext v; simp [updateEntry, sq]
            rw [hsimp, if_pos ⟨rfl, rfl⟩]
            have hmul : HasDerivAt (fun v : ℝ => v * r' l) (1 * r' l) (J k l) :=
              (hasDerivAt_id (J k l)).mul_const (r' l)
            have hprod : HasDerivAt (fun v : ℝ => (v * r' l) * (v * r' l))
                (1 * r' l * (J k l * r' l) + J k l * r' l * (1 * r' l)) (J k l) :=
              hmul.mul hmul
            have hval : 1 * r' l * (J k l * r' l) + J k l * r' l * (1 * r' l) =
                2 * J k l * (r' l) ^ 2 := by ring
            rwa [hval] at hprod
          · have hsimp : (fun v => (updateEntry J k0 l0 v k l * r' l) ^ 2) =
                fun _ => (J k l * r' l) ^ 2 := by
              funext v; simp [updateEntry, hkl]
            rw [hsimp, if_neg hkl]
            exact hasDerivAt_const (J k0 l0) ((J k l * r' l) ^ 2)))
  have hcollapse :
      ∑ k : Fin N, ∑ l : Fin N,
        (if k = k0 ∧ l = l0 then 2 * J k0 l0 * (r' l0) ^ 2 else 0) =
      2 * J k0 l0 * (r' l0) ^ 2 := by
    rw [Finset.sum_eq_single k0]
    · rw [Finset.sum_eq_single l0]
      · simp
      · intro l _ hl
        simp [hl]
      · intro hl0; exact absurd (Finset.mem_univ l0) hl0
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [hk]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0
  rwa [hcollapse] at hsum

/-! ### Target 3: Regularized EMG Objective Convexity & Jacobian Regularizer Derivative -/

theorem solution_regularized_loss_convexity : TargetRegularizedLossConvexity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C M N I S T Δt α β γ B J W bz r r' emg hT hΔt hα hβ hγ
    have hE := emgError_nonneg hT hΔt W bz r emg
    have hL2 : 0 ≤ regL2 B W := add_nonneg (frobSq_nonneg B) (frobSq_nonneg W)
    have hFR := regFR_nonneg hT hΔt r
    have hJ := regJ_nonneg hT hΔt J r'
    refine ⟨hE, ?_, hL2, hFR, hJ⟩
    unfold totalRegLoss
    have t1 : 0 ≤ α * regL2 B W := mul_nonneg hα hL2
    have t2 : 0 ≤ β * regFR T Δt r := mul_nonneg hβ hFR
    have t3 : 0 ≤ γ * regJ T Δt J r' := mul_nonneg hγ hJ
    linarith
  · intro C M N I S T Δt α β γ t B J W1 W2 bz1 bz2 r r' emg hT hΔt _hα _hβ _hγ ht0 ht1
    rw [totalRegLoss_convex_identity]
    have ht1_nn : 0 ≤ 1 - t := by linarith
    have hpref : 0 ≤ 1 / ((C : ℝ) * (M : ℝ) * T) :=
      div_nonneg zero_le_one (mul_nonneg (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg M)) (le_of_lt hT))
    have hsum_nn : 0 ≤
        ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt)
    have hdrop : 0 ≤ t * (1 - t) * ((1 / ((C : ℝ) * (M : ℝ) * T)) *
        ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt) :=
      mul_nonneg (mul_nonneg ht0 ht1_nn) (mul_nonneg hpref hsum_nn)
    linarith
  · intro C M N I S _ _ _ T Δt α β γ B J W1 W2 bz1 bz2 r r' emg hT hΔt hα _hβ _hγ hmin1 hmin2
    set Wm : Matrix (Fin M) (Fin N) ℝ := fun m k => (1 / 2 : ℝ) * W1 m k + (1 - 1 / 2) * W2 m k
    set bzm : Fin M → ℝ := fun m => (1 / 2 : ℝ) * bz1 m + (1 - 1 / 2) * bz2 m
    have heq : totalRegLoss T Δt α β γ B J W1 bz1 r r' emg =
        totalRegLoss T Δt α β γ B J W2 bz2 r r' emg :=
      le_antisymm (hmin1 W2 bz2) (hmin2 W1 bz1)
    have hmid_ge : totalRegLoss T Δt α β γ B J W1 bz1 r r' emg ≤
        totalRegLoss T Δt α β γ B J Wm bzm r r' emg := hmin1 Wm bzm
    have hid := totalRegLoss_convex_identity T Δt α β γ (1 / 2) B J W1 W2 bz1 bz2 r r' emg
    have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (NeZero.pos C)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
    have hpref_pos : 0 < 1 / ((C : ℝ) * (M : ℝ) * T) :=
      div_pos zero_lt_one (mul_pos (mul_pos hCpos hMpos) hT)
    set resSum : ℝ :=
      ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
        (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c s) m) ^ 2 * Δt
    have hres_nn : 0 ≤ resSum :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt)
    have hfrob_nn : 0 ≤ frobSq (fun m k => W1 m k - W2 m k) := frobSq_nonneg _
    have hboth0 :
        (1 / 4 : ℝ) * ((1 / ((C : ℝ) * (M : ℝ) * T)) * resSum) +
        (1 / 4 : ℝ) * (α * frobSq (fun m k => W1 m k - W2 m k)) ≤ 0 := by
      dsimp [Wm, bzm] at hmid_ge
      linarith
    have hterm_res : 0 ≤ (1 / 4 : ℝ) * ((1 / ((C : ℝ) * (M : ℝ) * T)) * resSum) :=
      mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hpref_pos) hres_nn)
    have hterm_W : 0 ≤ (1 / 4 : ℝ) * (α * frobSq (fun m k => W1 m k - W2 m k)) :=
      mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hα) hfrob_nn)
    have hfrob0 : frobSq (fun m k => W1 m k - W2 m k) = 0 := by
      have h0 : α * frobSq (fun m k => W1 m k - W2 m k) = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hα)
    have hW_eq : W1 = W2 := by
      ext m k
      have hm0 : ∑ j : Fin N, (W1 m j - W2 m j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).mp
          hfrob0 m (Finset.mem_univ m)
      have hmk0 : (W1 m k - W2 m k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hm0 k (Finset.mem_univ k)
      linarith [sq_eq_zero_iff.mp hmk0]
    have hres0 : resSum = 0 := by
      have h0 : (1 / ((C : ℝ) * (M : ℝ) * T)) * resSum = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hpref_pos)
    have hbz_eq : bz1 = bz2 := by
      funext m
      let c0 : Fin C := ⟨0, NeZero.pos C⟩
      let s0 : Fin S := ⟨0, NeZero.pos S⟩
      have hc0 : ∑ m' : Fin M, ∑ s : Fin S,
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c0 s) m') ^ 2 * Δt = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => Finset.sum_nonneg fun m' _ =>
          Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt))).mp
          hres0 c0 (Finset.mem_univ c0)
      have hm0 : ∑ s : Fin S,
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c0 s) m) ^ 2 * Δt = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun m' _ =>
          Finset.sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt))).mp
          hc0 m (Finset.mem_univ m)
      have hs0 :
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c0 s0) m) ^ 2 * Δt = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (le_of_lt hΔt))).mp
          hm0 s0 (Finset.mem_univ s0)
      have hsq0 :
          (emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c0 s0) m) ^ 2 = 0 :=
        (mul_eq_zero.mp hs0).resolve_right (ne_of_gt hΔt)
      have hlin0 : emgReadout (fun m k => W1 m k - W2 m k) (fun m => bz1 m - bz2 m) (r c0 s0) m = 0 :=
        sq_eq_zero_iff.mp hsq0
      rw [hW_eq] at hlin0
      unfold emgReadout at hlin0
      simp only [sub_self, zero_mul, Finset.sum_const_zero, zero_add] at hlin0
      linarith
    exact ⟨hW_eq, hbz_eq⟩
  · intro C N S T Δt J r' k0 l0
    have hfun :
        (fun v => regJ T Δt (updateEntry J k0 l0 v) r') =
          fun v => (1 / ((C : ℝ) * T)) *
            ∑ c : Fin C, ∑ s : Fin S, jacFrobSq (updateEntry J k0 l0 v) (r' c s) * Δt := rfl
    rw [hfun]
    have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin C)))
      (A := fun c v => ∑ s : Fin S, jacFrobSq (updateEntry J k0 l0 v) (r' c s) * Δt)
      (A' := fun c => ∑ s : Fin S, (2 * J k0 l0 * (r' c s l0) ^ 2) * Δt)
      (x := J k0 l0)
      (fun c _ =>
        HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin S)))
          (A := fun s v => jacFrobSq (updateEntry J k0 l0 v) (r' c s) * Δt)
          (A' := fun s => (2 * J k0 l0 * (r' c s l0) ^ 2) * Δt)
          (x := J k0 l0)
          (fun s _ => (hasDerivAt_jacFrobSq_updateEntry J (r' c s) k0 l0).mul_const Δt))
    have hscaled := hsum.const_mul (1 / ((C : ℝ) * T))
    have hval :
        (1 / ((C : ℝ) * T)) * ∑ c : Fin C, ∑ s : Fin S, (2 * J k0 l0 * (r' c s l0) ^ 2) * Δt =
        (2 / ((C : ℝ) * T)) * ∑ c : Fin C, ∑ s : Fin S, J k0 l0 * (r' c s l0) ^ 2 * Δt := by
      have h2 :
          ∑ c : Fin C, ∑ s : Fin S, (2 * J k0 l0 * (r' c s l0) ^ 2) * Δt =
          2 * ∑ c : Fin C, ∑ s : Fin S, J k0 l0 * (r' c s l0) ^ 2 * Δt := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        ring
      rw [h2]; ring
    rwa [hval] at hscaled
  · intro C N S T Δt t J1 J2 r' hT hΔt ht0 ht1
    unfold regJ jacFrobSq
    have ht1_nn : 0 ≤ 1 - t := by linarith
    have hpref : 0 ≤ 1 / ((C : ℝ) * T) :=
      div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg C) (le_of_lt hT))
    have hterm : ∀ (c : Fin C) (s : Fin S) (k l : Fin N),
        ((t * J1 k l + (1 - t) * J2 k l) * r' c s l) ^ 2 ≤
        t * (J1 k l * r' c s l) ^ 2 + (1 - t) * (J2 k l * r' c s l) ^ 2 := by
      intro c s k l
      have hid :
          t * (J1 k l * r' c s l) ^ 2 + (1 - t) * (J2 k l * r' c s l) ^ 2 -
            ((t * J1 k l + (1 - t) * J2 k l) * r' c s l) ^ 2 =
          t * (1 - t) * ((J1 k l - J2 k l) * r' c s l) ^ 2 := by ring
      have hnn : 0 ≤ t * (1 - t) * ((J1 k l - J2 k l) * r' c s l) ^ 2 :=
        mul_nonneg (mul_nonneg ht0 ht1_nn) (sq_nonneg _)
      linarith
    have hsum_le :
        ∑ c : Fin C, ∑ s : Fin S,
          (∑ k : Fin N, ∑ l : Fin N, ((t * J1 k l + (1 - t) * J2 k l) * r' c s l) ^ 2) * Δt ≤
        t * ∑ c : Fin C, ∑ s : Fin S,
          (∑ k : Fin N, ∑ l : Fin N, (J1 k l * r' c s l) ^ 2) * Δt +
        (1 - t) * ∑ c : Fin C, ∑ s : Fin S,
          (∑ k : Fin N, ∑ l : Fin N, (J2 k l * r' c s l) ^ 2) * Δt := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun s _ => ?_
      have hinner :
          ∑ k : Fin N, ∑ l : Fin N, ((t * J1 k l + (1 - t) * J2 k l) * r' c s l) ^ 2 ≤
          t * (∑ k : Fin N, ∑ l : Fin N, (J1 k l * r' c s l) ^ 2) +
          (1 - t) * (∑ k : Fin N, ∑ l : Fin N, (J2 k l * r' c s l) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun l _ => hterm c s k l
      have hmul := mul_le_mul_of_nonneg_right hinner (le_of_lt hΔt)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_le hpref
    linarith

end BioProblems.Proofs.MotorCortexRNNDynamics
