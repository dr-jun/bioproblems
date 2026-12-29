import BioProblems.Statements.NSitePhosphorylationMultistability

/-!
# Formal Proofs for N-Site Phosphorylation Systems with 2N - 1 Steady States

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
two verbatim published errata (`L970-L971/L978-L979` sign flips in `Q_1, Q_3` and `L1543` extra
`1/xi` in `Gamma_{A_P}`) for Flockerzi, Holstein & Conradi (2013/2014, *Bull. Math. Biol.*,
`arXiv:1312.4774`).
-/

namespace BioProblems.NSitePhosphorylationMultistability

noncomputable section

/-! ### Suite 1: N-Site Stoichiometry Conservation (`Z S = 0`) & Steady-State Kernel (`S E = 0`) (`L604-L647`) -/

theorem solution_nsite_stoichiometry_conservation_and_steady_kernel :
    -- For EVERY phosphorylation stage `i` (6 mass-action reactions: kinase binding/unbinding/catalysis
    -- `r1, r2, r3` and phosphatase binding/unbinding/catalysis `r4, r5, r6`),
    -- (1) Enzyme conservation `E1 + sum A_{(i-1)P} E1` and `E2 + sum A_{iP} E2` and total substrate
    --     `sum A_{iP} + sum A_{(i-1)P} E1 + sum A_{iP} E2` are identically conserved (`Z S = 0`)!
    -- (2) Any flux vector `r = E_0 * [lam1, lam2, lam3]^T = [lam1+lam3, lam1, lam3, lam2+lam3, lam2, lam3]`
    --     produces ZERO net rate on every species (`S E = 0`)!
    (∀ r1 r2 r3 r4 r5 r6 : ℝ,
      let dE1 := -r1 + r2 + r3
      let dE2 := -r4 + r5 + r6
      let dAim1 := -r1 + r2 + r6
      let dAi := r3 - r4 + r5
      let dCE1 := r1 - r2 - r3
      let dCE2 := r4 - r5 - r6
      dE1 + dCE1 = 0 ∧ dE2 + dCE2 = 0 ∧ dAim1 + dAi + dCE1 + dCE2 = 0) ∧
    (∀ lam1 lam2 lam3 : ℝ,
      let r1 := lam1 + lam3
      let r2 := lam1
      let r3 := lam3
      let r4 := lam2 + lam3
      let r5 := lam2
      let r6 := lam3
      (-r1 + r2 + r3 = 0) ∧ (-r4 + r5 + r6 = 0) ∧
      (-r1 + r2 + r6 = 0) ∧ (r3 - r4 + r5 = 0) ∧
      (r1 - r2 - r3 = 0) ∧ (r4 - r5 - r6 = 0)) := by
  refine ⟨fun _ _ _ _ _ _ => ⟨by ring, by ring, by ring⟩,
    fun _ _ _ => ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩⟩

/-! ### Suite 2: Exact Rational Elimination Identities `F_3` (`L929-L932`) & `P(xi)` (`L1023-L1033`) -/

theorem solution_rational_elimination_f3_and_polynomial_p_identities :
    -- Exact `Eq. eq:polyrel` (`L929-L932`)
    (∀ a1 a3 w1 w3 O4 O6 xi : ℝ,
      f3Fn a1 a3 w1 w3 O4 O6 xi = (O4 / w1) * deltaFn a1 a3 w1 w3 xi + (a1 * xi / w1) * f1Fn O4 O6 w1 w3 ∧
      f3Fn a1 a3 w1 w3 O4 O6 xi = (O6 / w3) * deltaFn a1 a3 w1 w3 xi + (a3 / w3) * f1Fn O4 O6 w1 w3) ∧
    -- Exact polynomial reduction `Eq. polyp` (`L1023-L1033`):
    -- `(w1 + w3) * w2 * qTrue = A * Delta^2 + B * Delta * F_1 - C * F_1^2`!
    (∀ a1 a3 w1 w2 w3 O2 O4 O6 xi : ℝ, w1 ≠ 0 → w2 ≠ 0 → w3 ≠ 0 →
      let D := deltaFn a1 a3 w1 w3 xi
      let F1 := f1Fn O4 O6 w1 w3
      (w1 + w3) * w2 * qTrue a1 a3 w1 w2 w3 O2 O4 O6 xi =
        polyA O2 O4 O6 * D ^ 2 + polyB a1 a3 w2 O2 O4 O6 xi * D * F1 -
          polyC a1 a3 w1 w2 w3 xi * F1 ^ 2) := by
  refine ⟨fun a1 a3 w1 w3 O4 O6 xi => by unfold f3Fn deltaFn f1Fn; exact ⟨by ring, by ring⟩, ?_⟩
  intro a1 a3 w1 w2 w3 O2 O4 O6 xi hw1 hw2 hw3
  dsimp only
  unfold qTrue deltaFn f1Fn f3Fn polyA polyB polyC
  field_simp [hw1, hw2, hw3]
  ring

/-! ### Suite 3: Admissible Quadratic Root Equivalence (`Prop. prop:poly_sol`) & `xi = xi*` Uniqueness (`L1111`) -/

theorem solution_admissible_quadratic_root_equivalence_and_xistar_uniqueness :
    -- For `A > 0, C > 0` and admissible `F1 * D > 0` (`Eq. admiss1G`):
    -- `A D^2 + B D F1 - C F1^2 = 0 <-> 2 C F1 = D (B + sqrt(B^2 + 4 A C))` (`Prop. prop:poly_sol`, L1058)!
    (∀ A B C D F1 : ℝ, 0 < A → 0 < C → 0 < F1 * D →
      (A * D ^ 2 + B * D * F1 - C * F1 ^ 2 = 0 ↔
        2 * C * F1 = D * (B + Real.sqrt (B ^ 2 + 4 * A * C)))) ∧
    -- At `xi = xi*` (`Remark rem:excase(b)`, L1111): for `A > 0, C > 0`, `A + B eta - C eta^2 = 0`
    -- has a UNIQUE positive root `eta0 = (B + sqrt(B^2 + 4 A C)) / (2 C) > 0`!
    (∀ A B C : ℝ, 0 < A → 0 < C →
      let eta0 := (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * C)
      0 < eta0 ∧ A + B * eta0 - C * eta0 ^ 2 = 0 ∧
      ∀ eta : ℝ, 0 < eta → A + B * eta - C * eta ^ 2 = 0 → eta = eta0) := by
  have hdisc : ∀ A B C : ℝ, 0 < A → 0 < C →
      Real.sqrt (B ^ 2 + 4 * A * C) ^ 2 = B ^ 2 + 4 * A * C ∧
      |B| < Real.sqrt (B ^ 2 + 4 * A * C) := by
    intro A B C hA hC
    have hpos : 0 < B ^ 2 + 4 * A * C := by nlinarith [sq_nonneg B]
    refine ⟨Real.sq_sqrt (le_of_lt hpos), ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg B) (by nlinarith)
  refine ⟨?_, ?_⟩
  · intro A B C D F1 hA hC hFD
    obtain ⟨hsq, habs⟩ := hdisc A B C hA hC
    set S := Real.sqrt (B ^ 2 + 4 * A * C)
    have hB_lt_S : B < S := lt_of_le_of_lt (le_abs_self B) habs
    have hnegB_lt_S : -B < S := lt_of_le_of_lt (neg_le_abs B) habs
    have hDne : D ≠ 0 := fun h => by rw [h, mul_zero] at hFD; exact lt_irrefl 0 hFD
    have hfac : (2 * C * F1 - D * (B + S)) * (2 * C * F1 - D * (B - S)) =
        -4 * C * (A * D ^ 2 + B * D * F1 - C * F1 ^ 2) := by
      linear_combination -(D ^ 2) * hsq
    constructor
    · intro h0
      have hprod0 : (2 * C * F1 - D * (B + S)) * (2 * C * F1 - D * (B - S)) = 0 := by
        rw [hfac, h0, mul_zero]
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · linarith
      · -- Second branch contradicts `F1 * D > 0` because `B - S < 0`!
        have hmul : 2 * C * (F1 * D) = D ^ 2 * (B - S) := by nlinarith
        have hLHS : 0 < 2 * C * (F1 * D) := by nlinarith
        have hRHS : D ^ 2 * (B - S) < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hDne) (by linarith)
        linarith
    · intro h1
      have hprod0 : -4 * C * (A * D ^ 2 + B * D * F1 - C * F1 ^ 2) = 0 := by
        rw [← hfac, sub_eq_zero.mpr h1, zero_mul]
      nlinarith
  · intro A B C hA hC
    dsimp only
    obtain ⟨hsq, habs⟩ := hdisc A B C hA hC
    set S := Real.sqrt (B ^ 2 + 4 * A * C)
    have hnegB_lt_S : -B < S := lt_of_le_of_lt (neg_le_abs B) habs
    have hB_lt_S : B < S := lt_of_le_of_lt (le_abs_self B) habs
    have hC0 : C ≠ 0 := ne_of_gt hC
    refine ⟨div_pos (by linarith) (by linarith), ?_, ?_⟩
    · field_simp [hC0]; linear_combination -hsq
    · intro eta heta h0
      have hfac : (2 * C * eta - (B + S)) * (2 * C * eta - (B - S)) =
          -4 * C * (A + B * eta - C * eta ^ 2) := by
        linear_combination -hsq
      rw [h0, mul_zero] at hfac
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact (eq_div_iff (by linarith : 2 * C ≠ 0)).mpr (by linarith)
      · exfalso; nlinarith

/-! ### Suite 4: Graphical Collinearity Test for Coset Multistationarity (`Remark rem:graph_excl`, L1662-L1677) -/

theorem solution_coset_multistationarity_collinearity_test :
    -- Under coset scaling `b_i = (g^L)_i * a_i`, consecutive phosphoforms scale as
    -- `Gamma_{A_{iP}} = xi^i * Gamma_A` (`Eq. eq:phs_comp`, L1560), so every measured ratio
    -- `beta_i = b_{i} / b_{i-1}` equals `xi * alpha_i` (`alpha_i = a_i / a_{i-1}`), forcing
    -- exact collinearity through the origin: `alpha_i * beta_j = alpha_j * beta_i` for all `i, j`!
    ∀ {n : ℕ} (a b : Fin (n + 1) → ℝ) (gA xi : ℝ),
      (∀ i, 0 < a i) → 0 < gA → 0 < xi →
      (∀ i : Fin (n + 1), b i = (xi ^ (i : ℕ) * gA) * a i) →
      (∀ i : Fin n,
        let alpha_i := a i.succ / a i.castSucc
        let beta_i := b i.succ / b i.castSucc
        beta_i = xi * alpha_i) ∧
      (∀ i j : Fin n,
        (a i.succ / a i.castSucc) * (b j.succ / b j.castSucc) =
          (a j.succ / a j.castSucc) * (b i.succ / b i.castSucc)) := by
  intro n a b gA xi ha hgA hxi hscale
  have hrel : ∀ i : Fin n, b i.succ / b i.castSucc = xi * (a i.succ / a i.castSucc) := by
    intro i
    rw [hscale i.succ, hscale i.castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, pow_succ]
    have hxip : xi ^ (i : ℕ) ≠ 0 := pow_ne_zero _ (ne_of_gt hxi)
    field_simp [hxip, ne_of_gt hgA, ne_of_gt (ha i.castSucc)]
  refine ⟨hrel, fun i j => by rw [hrel i, hrel j]; ring⟩

/-! ### Suite 5: Two Verbatim Published Errata (`L970-L971 / L978-L979` & `L1543`) -/

theorem solution_verbatim_errata_q1_q3_sign_flip_and_gamma_ap_xi_factor :
    -- Erratum 1 (`L970-L971` & `L978-L979`): printed `Q_1` and `Q_3` flip the sign of the
    -- `(Omega_2 / w_2) * (a_1 xi / w_1)` (resp. `a_3 / w_3`) term inside `Delta F_1`,
    -- disagreeing with `Q` (`L959`) and `B_h` (`L1000`) by exactly `2 * Delta * F_1 * ...`!
    (∀ a1 a3 w1 w2 w3 O2 O4 O6 xi : ℝ, w1 ≠ 0 → w2 ≠ 0 → w3 ≠ 0 →
      qTrue a1 a3 w1 w2 w3 O2 O4 O6 xi - q1Printed a1 a3 w1 w2 w3 O2 O4 O6 xi =
        2 * deltaFn a1 a3 w1 w3 xi * f1Fn O4 O6 w1 w3 * (O2 / w2) * (a1 * xi / w1) ∧
      qTrue a1 a3 w1 w2 w3 O2 O4 O6 xi - q3Printed a1 a3 w1 w2 w3 O2 O4 O6 xi =
        2 * deltaFn a1 a3 w1 w3 xi * f1Fn O4 O6 w1 w3 * (O2 / w2) * (a3 / w3)) ∧
    -- Erratum 2 (`L1543`, `Eq. biogli01`): printed `Gamma_{A_P} = Delta / (xi F_1)` has an extra
    -- `1 / xi` factor vs its own RHS `xi * Gamma_A = Delta / F_1`, failing for EVERY `xi != 1`!
    (∀ D F1 xi : ℝ, D ≠ 0 → F1 ≠ 0 → xi ≠ 0 →
      gammaAPPrinted D F1 xi = gammaAPTrue D F1 / xi ∧
      (xi ≠ 1 → gammaAPPrinted D F1 xi ≠ gammaAPTrue D F1)) := by
  refine ⟨?_, ?_⟩
  · intro a1 a3 w1 w2 w3 O2 O4 O6 xi hw1 hw2 hw3
    unfold qTrue q1Printed q3Printed deltaFn f1Fn f3Fn
    exact ⟨by field_simp [hw1, hw2, hw3]; ring, by field_simp [hw1, hw2, hw3]; ring⟩
  · intro D F1 xi hD hF1 hxi
    unfold gammaAPPrinted gammaAPTrue
    refine ⟨by field_simp [hF1, hxi], fun hne heq => ?_⟩
    have h1 : D / (xi * F1) = D / F1 := heq
    field_simp [hD, hF1, hxi] at h1
    exact hne h1.symm

end

end BioProblems.NSitePhosphorylationMultistability
