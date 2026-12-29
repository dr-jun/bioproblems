import BioProblems.Statements.EpileptorBurstingBifurcationUnfolding

/-!
# Formal Proofs for Bifurcations and Bursting in the Epileptor

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit (`Eq. 9` dropped `x = 0` root, `Eq. 12` verbatim duplicate of `Eq. 6`) for
Saggio and Jirsa (2024, *PLoS Comput. Biol.* 20(3):e1011903, `PMC10947678.xml`).
-/

namespace BioProblems.EpileptorBurstingBifurcationUnfolding

noncomputable section

/-! ### Suite 1: Nullcline Reduction & Switching-Boundary `C^0` Continuity (`Eqs. 5, 7`) -/

theorem solution_nullcline_reduction_and_border_continuity :
    (∀ p : EpileptorParams, ∀ x y : ℝ, p.N ≠ 0 →
      (yDot p x y = 0 ↔ y = yNullcline p x)) ∧
    (∀ p : EpileptorParams, ∀ x : ℝ, p.N ≠ 0 →
      xDotLeft p x (yNullcline p x) = reducedLeft p x ∧
      xDotRight p x (yNullcline p x) = reducedRight p x) ∧
    (∀ p : EpileptorParams, ∀ y : ℝ,
      xDotLeft p 0 y = xDotRight p 0 y ∧
      reducedLeft p 0 = reducedRight p 0 ∧
      reducedLeft p 0 = p.mu - muSNZero p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p x y hN
    unfold yDot yNullcline
    constructor
    · intro h; field_simp [hN]; linarith
    · intro h; rw [h]; field_simp [hN]; ring
  · intro p x hN
    unfold xDotLeft xDotRight yNullcline reducedLeft reducedRight
    constructor <;> (field_simp [hN]; ring)
  · intro p y
    unfold xDotLeft xDotRight reducedLeft reducedRight muSNZero
    refine ⟨by ring, by ring, by ring⟩

/-! ### Suite 2: Jacobian Determinant Factorization & Exact Saddle-Node Curves `SN_-`, `SN_+`, `SN_0` (`Eqs. 8-10`) -/

theorem solution_jacobian_det_factorization_and_sn_curves :
    (∀ p : EpileptorParams, ∀ x : ℝ, p.N ≠ 0 →
      detLeft p x = x * (3 * p.a * p.N * x + 2 * p.N * (p.b - p.nu * p.B / p.N))) ∧
    (∀ p : EpileptorParams, p.a ≠ 0 → p.N ≠ 0 →
      let xsn := -2 * (p.b - p.nu * p.B / p.N) / (3 * p.a)
      detLeft p xsn = 0 ∧
      (reducedLeft p xsn = 0 ↔ p.mu = muSNMinus p)) ∧
    (∀ p : EpileptorParams, p.B ≠ 0 → p.nu ≠ 0 → p.N ≠ 0 →
      let xsp := p.mBar * p.N / (2 * p.nu * p.B)
      detRight p xsp = 0 ∧
      (reducedRight p xsp = 0 ↔ p.mu = muSNPlus p)) ∧
    (∀ p : EpileptorParams,
      reducedLeft p 0 = 0 ↔ p.mu = muSNZero p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x hN
    unfold detLeft; field_simp [hN]; ring
  · intro p ha hN
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold detLeft; field_simp [ha, hN]; ring
    · unfold reducedLeft muSNMinus
      have hdiff : p.a * (-2 * (p.b - p.nu * p.B / p.N) / (3 * p.a)) ^ 3 +
          (p.b - p.nu * p.B / p.N) * (-2 * (p.b - p.nu * p.B / p.N) / (3 * p.a)) ^ 2 +
          (p.mu - p.nu * p.y0 / p.N) =
          p.mu - (p.nu * p.y0 / p.N - 4 / (27 * p.a ^ 2) * (p.b - p.nu * p.B / p.N) ^ 3) := by
        field_simp [ha, hN]; ring
      rw [hdiff]; exact sub_eq_zero
  · intro p hB hnu hN
    dsimp only
    refine ⟨?_, ?_⟩
    · unfold detRight; field_simp [hB, hnu]; ring
    · unfold reducedRight muSNPlus
      have hdiff : -(p.nu * p.B / p.N) * (p.mBar * p.N / (2 * p.nu * p.B)) ^ 2 +
          p.mBar * (p.mBar * p.N / (2 * p.nu * p.B)) + (p.mu - p.nu * p.y0 / p.N) =
          p.mu - (p.nu * p.y0 / p.N - p.N * p.mBar ^ 2 / (4 * p.B * p.nu)) := by
        field_simp [hB, hnu, hN]; ring
      rw [hdiff]; exact sub_eq_zero
  · intro p
    unfold reducedLeft muSNZero
    constructor <;> intro h <;> linarith

/-! ### Suite 3: Hopf Trace Condition & Right-Branch Bogdanov-Takens Locus (`Eq. 11`) -/

theorem solution_hopf_trace_and_bogdanov_takens_conditions :
    (∀ p : EpileptorParams, trRight p = 0 ↔ p.mBar = -p.N) ∧
    (∀ p : EpileptorParams, p.a ≠ 0 → 0 ≤ 4 * p.b ^ 2 - 12 * p.a * p.N →
      let s := Real.sqrt (4 * p.b ^ 2 - 12 * p.a * p.N)
      trLeft p ((-2 * p.b + s) / (6 * p.a)) = 0 ∧
      trLeft p ((-2 * p.b - s) / (6 * p.a)) = 0) ∧
    (∀ p : EpileptorParams, p.B ≠ 0 → p.nu ≠ 0 → p.N ≠ 0 → p.mBar = -p.N →
      let xbt := -(p.N ^ 2) / (2 * p.nu * p.B)
      trRight p = 0 ∧ detRight p xbt = 0 ∧
      muSNPlus p = p.nu * p.y0 / p.N - p.N ^ 3 / (4 * p.B * p.nu)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold trRight
    constructor <;> intro h <;> linarith
  · intro p ha hd
    dsimp only
    set s := Real.sqrt (4 * p.b ^ 2 - 12 * p.a * p.N)
    have hsq : s ^ 2 = 4 * p.b ^ 2 - 12 * p.a * p.N := Real.sq_sqrt hd
    unfold trLeft
    constructor <;> (field_simp [ha]; nlinarith [hsq])
  · intro p hB hnu hN hm
    dsimp only
    unfold trRight detRight muSNPlus
    rw [hm]
    refine ⟨by ring, by field_simp [hB, hnu]; ring, by field_simp [hB, hnu, hN]⟩

/-! ### Suite 4: Canonical Epileptor Left-Branch Non-Hopf & Right-Branch Bogdanov-Takens (`Eq. 3`) -/

theorem solution_canonical_epileptor_left_branch_no_hopf :
    -- Canonical left-branch trace is strictly below -1 for all x < 0 (no left-branch Hopf!)
    (∀ mBar mu x : ℝ, x < 0 → trLeft (canonParams mBar mu) x < -1) ∧
    -- Canonical saddle-node coordinate & critical mu values
    (∀ mBar mu : ℝ,
      let p := canonParams mBar mu
      detLeft p (-4 / 3) = 0 ∧ muSNMinus p = 5 / 27 ∧ muSNZero p = -1 ∧
      muSNPlus p = -1 - mBar ^ 2 / 20 ∧ muSNPlus p ≤ muSNZero p ∧ muSNZero p < muSNMinus p) ∧
    -- Canonical right-branch Hopf (`mBar = 1`) has Bogdanov-Takens at `x = 1/10`, Hopf (`det > 0`) for `x > 1/10`
    (∀ mu x : ℝ,
      let p := canonParams 1 mu
      trRight p = 0 ∧ detRight p (1 / 10) = 0 ∧
      (0 < detRight p x ↔ 1 / 10 < x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mBar mu x hx
    unfold trLeft canonParams
    have hsq : 0 < x ^ 2 := sq_pos_of_neg hx
    nlinarith
  · intro mBar mu
    dsimp only
    unfold detLeft muSNMinus muSNZero muSNPlus canonParams
    refine ⟨by norm_num, by norm_num, by norm_num, by ring,
      by dsimp only; norm_num; nlinarith [sq_nonneg mBar], by norm_num⟩
  · intro mu x
    dsimp only
    unfold trRight detRight canonParams
    refine ⟨by norm_num, by norm_num, by constructor <;> intro h <;> linarith⟩

/-! ### Suite 5: Verbatim Audit of `Eq. (9)` Dropped `x = 0` Root & `Eq. (12)` Duplication (`PMC10947678.xml`) -/

theorem solution_verbatim_audit_eq9_border_root_and_eq12_duplication :
    -- Verbatim Audit 1 (`Eq. 9`): `x = 0` ALWAYS solves `detLeft p x = 0`, yet Eq. (9) drops it in the second `iff`
    (∀ p : EpileptorParams, detLeft p 0 = 0) ∧
    -- Concrete witness where `x = 0 != -2*(b - nu*B/N)/(3*a)` (`0 != -4/3`) yet both satisfy `detLeft = 0`
    (let p := canonParams 0 0
     detLeft p 0 = 0 ∧ detLeft p (-4 / 3) = 0 ∧ (0 : ℝ) ≠ -4 / 3) ∧
    -- Verbatim Audit 2 (`Eq. 12` repeats `Eq. 6`): `mBarCoupling` is quadratic in `z` with global minimum `m - x_2` at `z = 4`
    (∀ alpha m z x2 : ℝ, 0 ≤ alpha →
      m - x2 ≤ mBarCoupling alpha m z x2 ∧ mBarCoupling alpha m 4 x2 = m - x2) := by
  refine ⟨fun p => by unfold detLeft; ring, ?_, ?_⟩
  · dsimp only; unfold detLeft canonParams; norm_num
  · intro alpha m z x2 ha
    unfold mBarCoupling
    refine ⟨by nlinarith [sq_nonneg (z - 4)], by ring⟩

end

end BioProblems.EpileptorBurstingBifurcationUnfolding
