import BioProblems.Statements.JumpExitBarrier
open BioProblems.Statements.JumpExitBarrier

namespace BioProblems.Proofs.JumpExitBarrier

/- Lévy model, MET, EP, log-coordinate equation (0,18.4921), escape1 and escape2
   https://arxiv.org/src/1111.6540 -/

theorem solution_missing_tail (mapped tail v : ℝ) (ht : 0 < tail) (hv : 0 < v) :
    killed mapped tail v < mapped ∧ killed mapped tail v + tail*v = mapped := by
  unfold killed
  exact ⟨sub_lt_self _ (mul_pos ht hv), sub_add_cancel _ _⟩

theorem solution_log_error : killed (-1) (5/4) 1 = -9/4 ∧
    killed 0 (5/4) 1 ≠ 0 := by norm_num [killed]

theorem solution_escape_bound (p m jumps posvar large : ℝ)
    (hm : 9/10 ≤ m) (hj : jumps ≤ 5/10^10) (hv : posvar ≤ 1/3000)
    (hl : large ≤ 16/10^10) (hu : p ≤ 1-m+jumps+posvar+large) : p < 11/100 := by
  linarith

theorem solution_early_exit (x w drift v : ℝ) (hx : x ≤ 1+1/10000000)
    (hw : w ≤ -1/1000000) (hb : drift ≤ 13/10^10) (hv : v ≤ 1/1000000/2) :
    x+w+drift+v < 1 := by linarith

end BioProblems.Proofs.JumpExitBarrier
