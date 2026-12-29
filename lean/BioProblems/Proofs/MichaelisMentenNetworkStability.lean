import BioProblems.Statements.MichaelisMentenNetworkStability

/-!
# Formal Proofs for Global Stability of Michaelis-Menten Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Eduardo D. Sontag (2026, `arXiv:2610.24351`).
-/

namespace BioProblems.MichaelisMentenNetworkStability

noncomputable section

open Finset

/-! ### Suite 1: Michaelis-Menten Activation & Inhibition Elasticity / Gain Lemma (`Lemma lem:gain`, L162-L165) -/

theorem solution_michaelis_menten_elasticity_and_gain_lemma :
    -- Activation: `s |h'(s)| / h(s) = 1 - h(s)/a in (0, 1)` and `h(s) - s |h'(s)| = h(s)^2 / a > 0`
    (∀ a k s : ℝ, 0 < a → 0 < k → 0 < s →
      s * |hillActDeriv a k s| / hillAct a k s = 1 - hillAct a k s / a ∧
      0 < 1 - hillAct a k s / a ∧ 1 - hillAct a k s / a < 1 ∧
      hillAct a k s - s * |hillActDeriv a k s| = hillAct a k s ^ 2 / a) ∧
    -- Inhibition: identical elasticity & gain identities for `h_inh(s) = a k / (k + s)`!
    (∀ a k s : ℝ, 0 < a → 0 < k → 0 < s →
      s * |hillInhDeriv a k s| / hillInh a k s = 1 - hillInh a k s / a ∧
      0 < 1 - hillInh a k s / a ∧ 1 - hillInh a k s / a < 1 ∧
      hillInh a k s - s * |hillInhDeriv a k s| = hillInh a k s ^ 2 / a) := by
  refine ⟨?_, ?_⟩
  · intro a k s ha hk hs
    unfold hillAct hillActDeriv
    have hks : 0 < k + s := by linarith
    have hks0 : k + s ≠ 0 := ne_of_gt hks
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hs0 : s ≠ 0 := ne_of_gt hs
    have habs : |a * k / (k + s) ^ 2| = a * k / (k + s) ^ 2 := abs_of_pos (by positivity)
    rw [habs]
    have h1 : 1 - a * s / (k + s) / a = k / (k + s) := by field_simp [ha0, hks0]; ring
    refine ⟨by field_simp [ha0, hs0, hks0]; ring,
      by rw [h1]; exact div_pos hk hks,
      by rw [h1]; exact (div_lt_one hks).mpr (by linarith),
      by field_simp [ha0, hks0]; ring⟩
  · intro a k s ha hk hs
    unfold hillInh hillInhDeriv
    have hks : 0 < k + s := by linarith
    have hks0 : k + s ≠ 0 := ne_of_gt hks
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hk0 : k ≠ 0 := ne_of_gt hk
    have habs : |-(a * k / (k + s) ^ 2)| = a * k / (k + s) ^ 2 := by
      rw [abs_neg]; exact abs_of_pos (by positivity)
    rw [habs]
    have h1 : 1 - a * k / (k + s) / a = s / (k + s) := by field_simp [ha0, hks0]; ring
    refine ⟨by field_simp [ha0, hk0, hks0]; ring,
      by rw [h1]; exact div_pos hs hks,
      by rw [h1]; exact (div_lt_one hks).mpr (by linarith),
      by field_simp [ha0, hks0]; ring⟩

/-! ### Suite 2: Strict 1D Thompson-Metric Contraction (`Eq. eq:contract1d`, L169) -/

theorem solution_thompson_metric_strict_contraction_1d :
    -- Both activation and inhibition are STRICT contractions in logarithmic (Thompson) distance!
    (∀ a k s t : ℝ, 0 < a → 0 < k → 0 < s → 0 < t → s ≠ t →
      |Real.log (hillAct a k s) - Real.log (hillAct a k t)| < |Real.log s - Real.log t|) ∧
    (∀ a k s t : ℝ, 0 < a → 0 < k → 0 < s → 0 < t → s ≠ t →
      |Real.log (hillInh a k s) - Real.log (hillInh a k t)| < |Real.log s - Real.log t|) := by
  have hact_ord : ∀ a k t s : ℝ, 0 < a → 0 < k → 0 < t → t < s →
      |Real.log (hillAct a k s) - Real.log (hillAct a k t)| < |Real.log s - Real.log t| := by
    intro a k t s ha hk ht hts
    have hs : 0 < s := lt_trans ht hts
    unfold hillAct
    have h1 : a * t / (k + t) < a * s / (k + s) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith [mul_pos ha hk]
    have h2 : (a * s / (k + s)) / (a * t / (k + t)) < s / t := by
      have hrat : (a * s / (k + s)) / (a * t / (k + t)) = (s / t) * ((k + t) / (k + s)) := by
        field_simp [ne_of_gt ha, ne_of_gt ht, ne_of_gt (by linarith : 0 < k + s), ne_of_gt (by linarith : 0 < k + t)]
      rw [hrat]
      have hlt1 : (k + t) / (k + s) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [div_pos hs ht]
    have hlog1 : 0 < Real.log (a * s / (k + s)) - Real.log (a * t / (k + t)) :=
      sub_pos.mpr (Real.log_lt_log (by positivity) h1)
    have hlog2 : 0 < Real.log s - Real.log t := sub_pos.mpr (Real.log_lt_log ht hts)
    rw [abs_of_pos hlog1, abs_of_pos hlog2, ← Real.log_div (by positivity) (by positivity),
      ← Real.log_div (ne_of_gt hs) (ne_of_gt ht)]
    exact Real.log_lt_log (by positivity) h2
  have hinh_ord : ∀ a k t s : ℝ, 0 < a → 0 < k → 0 < t → t < s →
      |Real.log (hillInh a k s) - Real.log (hillInh a k t)| < |Real.log s - Real.log t| := by
    intro a k t s ha hk ht hts
    have hs : 0 < s := lt_trans ht hts
    unfold hillInh
    have h1 : a * k / (k + s) < a * k / (k + t) := div_lt_div_of_pos_left (by positivity) (by linarith) (by linarith)
    have h2 : (a * k / (k + t)) / (a * k / (k + s)) < s / t := by
      have hrat : (a * k / (k + t)) / (a * k / (k + s)) = (k + s) / (k + t) := by
        field_simp [ne_of_gt ha, ne_of_gt hk, ne_of_gt (by linarith : 0 < k + s), ne_of_gt (by linarith : 0 < k + t)]
      rw [hrat, div_lt_div_iff₀ (by linarith) ht]; nlinarith
    have hlog1 : 0 < Real.log (a * k / (k + t)) - Real.log (a * k / (k + s)) :=
      sub_pos.mpr (Real.log_lt_log (by positivity) h1)
    have hlog2 : 0 < Real.log s - Real.log t := sub_pos.mpr (Real.log_lt_log ht hts)
    rw [abs_sub_comm (Real.log (a * k / (k + s))), abs_of_pos hlog1, abs_of_pos hlog2,
      ← Real.log_div (by positivity) (by positivity), ← Real.log_div (ne_of_gt hs) (ne_of_gt ht)]
    exact Real.log_lt_log (by positivity) h2
  refine ⟨?_, ?_⟩
  · intro a k s t ha hk hs ht hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · rw [abs_sub_comm (Real.log (hillAct a k s)), abs_sub_comm (Real.log s)]
      exact hact_ord a k s t ha hk hs hst
    · exact hact_ord a k t s ha hk ht hts
  · intro a k s t ha hk hs ht hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · rw [abs_sub_comm (Real.log (hillInh a k s)), abs_sub_comm (Real.log s)]
      exact hinh_ord a k s t ha hk hs hst
    · exact hinh_ord a k t s ha hk ht hts

/-! ### Suite 3: Log-Coordinate Jacobian Strict Row-Diagonal Dominance (`Theorem thm:local`, L336-L366) -/

theorem solution_log_coordinate_strict_diagonal_dominance :
    ∀ {N : ℕ} (xi b : ℝ) (h a sabs : Fin N → ℝ),
      0 < xi → 0 ≤ b → (∀ j, 0 < a j) → (∀ j, 0 ≤ h j) →
      (∀ j, h j - sabs j = h j ^ 2 / a j) →
      let fi := b + ∑ j : Fin N, h j;
      -(fi / xi) + ∑ j : Fin N, sabs j / xi = -(diagDomQ b h a / xi) ∧
      ((0 < b ∨ ∃ j : Fin N, 0 < h j) → -(diagDomQ b h a / xi) < 0) := by
  intro N xi b h a sabs hxi hb ha hh hgain
  dsimp only
  unfold diagDomQ
  have hsum : ∑ j : Fin N, sabs j = (∑ j : Fin N, h j) - ∑ j : Fin N, h j ^ 2 / a j := by
    have h1 : ∀ j : Fin N, sabs j = h j - h j ^ 2 / a j := fun j => by linarith [hgain j]
    simp_rw [h1, Finset.sum_sub_distrib]
  have heq : -((b + ∑ j : Fin N, h j) / xi) + ∑ j : Fin N, sabs j / xi =
      -((b + ∑ j : Fin N, h j ^ 2 / a j) / xi) := by
    rw [← Finset.sum_div, hsum]
    field_simp [ne_of_gt hxi]
    ring
  refine ⟨heq, ?_⟩
  rintro (hb0 | ⟨j, hj⟩)
  · have hsum_nn : 0 ≤ ∑ k : Fin N, h k ^ 2 / a k :=
      Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (ha k))
    have hqpos : 0 < b + ∑ k : Fin N, h k ^ 2 / a k := by linarith
    exact neg_lt_zero.mpr (div_pos hqpos hxi)
  · have hterm : 0 < h j ^ 2 / a j := div_pos (sq_pos_of_pos hj) (ha j)
    have hle : h j ^ 2 / a j ≤ ∑ k : Fin N, h k ^ 2 / a k :=
      Finset.single_le_sum (fun k _ => div_nonneg (sq_nonneg _) (le_of_lt (ha k))) (Finset.mem_univ j)
    have hqpos : 0 < b + ∑ k : Fin N, h k ^ 2 / a k := by linarith
    exact neg_lt_zero.mpr (div_pos hqpos hxi)

/-! ### Suite 4: Forward-Invariant Attracting Box Ceiling (`Lemma lem:box`, L249-L259) -/

theorem solution_invariant_box_attracting_ceiling :
    (∀ a k s : ℝ, 0 < a → 0 < k → 0 ≤ s →
      0 ≤ hillAct a k s ∧ hillAct a k s < a ∧ 0 < hillInh a k s ∧ hillInh a k s ≤ a) ∧
    (∀ {N : ℕ} (d b : ℝ) (h a : Fin N → ℝ),
      0 < d → 0 ≤ b → (∀ j, h j ≤ a j) →
      let ci := (b + ∑ j : Fin N, a j) / d;
      -d * ci + (b + ∑ j : Fin N, h j) ≤ 0) := by
  refine ⟨?_, ?_⟩
  · intro a k s ha hk hs
    unfold hillAct hillInh
    have hks : 0 < k + s := by linarith
    refine ⟨div_nonneg (by positivity) (le_of_lt hks),
      (div_lt_iff₀ hks).mpr (by nlinarith),
      div_pos (by positivity) hks,
      (div_le_iff₀ hks).mpr (by nlinarith)⟩
  · intro N d b h a hd _ hle
    dsimp only
    have h1 : -d * ((b + ∑ j : Fin N, a j) / d) = -(b + ∑ j : Fin N, a j) := by
      field_simp [ne_of_gt hd]
    have hsum : ∑ j : Fin N, h j ≤ ∑ j : Fin N, a j := Finset.sum_le_sum fun j _ => hle j
    linarith

/-! ### Suite 5: Planar Inhibitory Toggle & Delay Contraction Lower Bound (`Eq. eq:planar`, L587, L669-L670) -/

theorem solution_planar_toggle_and_delay_contraction_bound :
    -- Exact planar inhibitory toggle diagonal-dominance margin (`L587`)
    (∀ alpha beta xi xj : ℝ, 0 < alpha → 0 < beta → 0 < xi → 0 < xj →
      -(hillInh alpha beta xj / xi) + xj * |hillInhDeriv alpha beta xj| / xi =
        -(alpha * beta ^ 2 / (xi * (beta + xj) ^ 2))) ∧
    -- Exact delay exponential contraction lower bound (`L669-L670`):
    -- for `0 <= r <= R` and `0 < sk < 1`, `(1 - sk) * exp(-R) * r <= exp(-sk * r) - exp(-r)`!
    (∀ sk r R : ℝ, 0 < sk → sk < 1 → 0 ≤ r → r ≤ R →
      (1 - sk) * Real.exp (-R) * r ≤ Real.exp (-sk * r) - Real.exp (-r)) := by
  refine ⟨?_, ?_⟩
  · intro alpha beta xi xj hal hbe hxi hxj
    unfold hillInh hillInhDeriv
    have hbx : 0 < beta + xj := by linarith
    have habs : |-(alpha * beta / (beta + xj) ^ 2)| = alpha * beta / (beta + xj) ^ 2 := by
      rw [abs_neg]; exact abs_of_pos (by positivity)
    rw [habs]
    field_simp [ne_of_gt hxi, ne_of_gt hbx]
    ring
  · intro sk r R _ hsk1 hr0 hrR
    -- Use `1 + (1 - sk) * r <= exp((1 - sk) * r)` multiplied by `exp(-r) >= exp(-R)`!
    have hexp : 1 + (1 - sk) * r ≤ Real.exp ((1 - sk) * r) := by
      linarith [Real.add_one_le_exp ((1 - sk) * r)]
    have hmul : (1 - sk) * r * Real.exp (-r) ≤ Real.exp (-sk * r) - Real.exp (-r) := by
      have hpos : 0 < Real.exp (-r) := Real.exp_pos (-r)
      have hprod : Real.exp ((1 - sk) * r) * Real.exp (-r) = Real.exp (-sk * r) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith
    have hmono : Real.exp (-R) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
    have hnn : 0 ≤ (1 - sk) * r := mul_nonneg (by linarith) hr0
    nlinarith

end

end BioProblems.MichaelisMentenNetworkStability
