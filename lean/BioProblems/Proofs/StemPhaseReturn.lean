import BioProblems.Statements.StemPhaseReturn

noncomputable section
namespace BioProblems.Proofs.StemPhaseReturn
open BioProblems.Statements.StemPhaseReturn

theorem solution_reset {r x : ℝ} (h : r ≤ x) (t : ℝ) :
    stepPhase r t x = Int.fract t := by
  unfold stepPhase prc
  rw [if_neg h.not_gt,add_sub_cancel_left]

theorem solution_rotation {r x : ℝ} (h : x < r) (t : ℝ) :
    stepPhase r t x = Int.fract (x+t) := by
  unfold stepPhase prc
  rw [if_pos h]
  simp

theorem solution_lock {r t : ℝ} (h : r ≤ Int.fract t) :
    stepPhase r t (Int.fract t) = Int.fract t := solution_reset h t

theorem solution_period_three :
    stepPhase (3/4) (1/4) (1/4)=1/2 ∧ stepPhase (3/4) (1/4) (1/2)=3/4 ∧
    stepPhase (3/4) (1/4) (3/4)=1/4 ∧ (1:ℝ)/4 ≠ 1/2 ∧ (1:ℝ)/4 ≠ 3/4 := by
  norm_num [stepPhase,prc,Int.fract]

theorem solution_first_hit {a b : ℝ} (h : a ≤ b) (f : ℕ → ℝ) {n : ℕ}
    (hn : b ≤ f n) (he : ∀ j < n, f j < a) :
    a ≤ f n ∧ ∀ j < n, f j < b := ⟨h.trans hn,fun j hj => (he j hj).trans_le h⟩

end BioProblems.Proofs.StemPhaseReturn
