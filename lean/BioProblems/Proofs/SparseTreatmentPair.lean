import BioProblems.Statements.SparseTreatmentPair
open BioProblems.Statements.SparseTreatmentPair

namespace BioProblems.Proofs.SparseTreatmentPair

/- state equations, cost, costdue, costduebis, lumpi2, Some remarks on sparsity
   https://arxiv.org/src/2603.14960 -/

theorem solution_sign_counterexample : boxKKT (-2) 2 1 1 (-2) 1 1 ∧
    (0:ℝ) < -(-2+1) ∧ ¬ (0:ℝ) < -(2+1) := by
  exact ⟨nonvacuous, by norm_num, by norm_num⟩

theorem solution_both_channels (L U b k g u w : ℝ) (hl : L < 0) (hr : 0 < U)
    (hb : 0 < b) (hk : 0 ≤ k) (hc : boxKKT L U b k g u w) :
    u=0 ↔ |g| ≤ k := by
  obtain ⟨hw,he,hv⟩ := hc
  constructor
  · rintro rfl
    have h1 := hv L ⟨le_rfl,hl.le.trans hr.le⟩
    have h2 := hv U ⟨hl.le.trans hr.le,le_rfl⟩
    have hz : g+k*w=0 := by
      rcases lt_trichotomy (g+k*w) 0 with h|h|h
      · nlinarith [mul_neg_of_neg_of_pos h hr]
      · exact h
      · nlinarith [mul_neg_of_pos_of_neg h hl]
    rw [show g = -(k*w) by linarith,abs_neg,abs_mul,abs_of_nonneg hk]
    exact mul_le_of_le_one_right hk hw
  · intro h
    by_contra ne
    have h0 := hv 0 ⟨hl.le,hr.le⟩
    have ha := (abs_le.mp h)
    have hp := mul_pos hb (sq_pos_of_ne_zero ne)
    rcases lt_or_gt_of_ne ne with hn|hn
    · rw [abs_of_neg hn] at he
      nlinarith [mul_le_mul_of_nonpos_right ha.2 hn.le, congrArg (fun t : ℝ => k*t) he]
    · rw [abs_of_pos hn] at he
      nlinarith [mul_le_mul_of_nonneg_right ha.1 hn.le, congrArg (fun t : ℝ => k*t) he]

end BioProblems.Proofs.SparseTreatmentPair
