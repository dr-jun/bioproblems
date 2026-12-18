import BioProblems.Statements.FlatNutrientCycle

open BioProblems.Statements.FlatNutrientCycle

/- LaTeX labels 1.13–1.155, thm:1.1a′, thm:1.1′, thm:1.2 and 1.17
   https://arxiv.org/src/2109.14291 -/
namespace BioProblems.Proofs.FlatNutrientCycle
noncomputable section

open Filter Topology

theorem solution_period_limit {P : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : strobe P r)
    (x : ℕ → ℝ) (hx : 0 < x 0) (recStep : ∀ n, x (n+1) = P (x n)) :
    Tendsto x atTop (𝓝 r) := by
  obtain ⟨hc,hm,hz,hf,up,dn⟩ := h
  have fixed (a : ℝ) (ha : Tendsto x atTop (𝓝 a)) : P a = a := by
    have ht := tendsto_add_atTop_nat 1
    have he : (P ∘ x) = fun n => x (n+1) := funext fun n => (recStep n).symm
    exact tendsto_nhds_unique ((hc.tendsto a).comp ha)
      (by rw [he]; exact ha.comp ht)
  rcases le_or_gt r (x 0) with h0|h0
  · have lower (n : ℕ) : r ≤ x n := by
      induction n with
      | zero => exact h0
      | succ n ih =>
        rw [recStep]
        exact hf.symm.trans_le (hm.monotoneOn hr (hr.trans ih) ih)
    have dec : Antitone x := antitone_nat_of_succ_le fun n => by
      rw [recStep]
      rcases (lower n).eq_or_lt with e|e
      · rw [← e, hf]
      · exact (dn _ e).le
    have hb : BddBelow (Set.range x) := ⟨r, by rintro _ ⟨n,rfl⟩; exact lower n⟩
    have ht := tendsto_atTop_ciInf dec hb
    have eq : r = ⨅ n, x n := le_antisymm (le_ciInf lower)
      (le_of_not_gt fun hi => (dn _ hi).ne (fixed _ ht))
    rwa [eq]
  · have b (n : ℕ) : 0 < x n ∧ x n < r := by
      induction n with
      | zero => exact ⟨hx,h0⟩
      | succ n ih =>
        rw [recStep]
        exact ⟨ih.1.trans (up _ ih.1 ih.2), (hm ih.1.le hr ih.2).trans_eq hf⟩
    have inc : Monotone x := monotone_nat_of_le_succ fun n => by
      rw [recStep]
      exact (up _ (b n).1 (b n).2).le
    have hb : BddAbove (Set.range x) := ⟨r, by rintro _ ⟨n,rfl⟩; exact (b n).2.le⟩
    have ht := tendsto_atTop_ciSup inc hb
    have hp := hx.trans_le (le_ciSup hb 0)
    have eq : (⨆ n, x n) = r := le_antisymm (ciSup_le fun n => (b n).2.le)
      (le_of_not_gt fun hi => (up _ hp hi).ne (fixed _ ht).symm)
    rwa [← eq]

theorem solution_factor (μ p s r : ℝ) (hm : 0 < μ) (hp : 0 < p)
    (h : 0 ≤ Real.tanh r) (k : Real.tanh r ≤ r) :
    -μ*s*r ≤ velocity μ p s r ∧ velocity μ p s r ≤ μ*(p-s)*r := by
  unfold velocity
  constructor <;> nlinarith [mul_nonneg (mul_pos hm hp).le h, mul_le_mul_of_nonneg_left k (mul_pos hm hp).le]

theorem solution_missing_mu (r : ℝ) (hr : 2 < r) (ht : Real.tanh r ≤ 1) :
    velocity 2 1 1 r < -r := by unfold velocity; linarith

theorem solution_no_uniform_bound (c r : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ∃ x : ℝ, 0 < x ∧ c < |x-r| := by
  exact ⟨r+c+1, by linarith, by rw [abs_of_pos (by linarith)]; linarith⟩

end
end BioProblems.Proofs.FlatNutrientCycle
