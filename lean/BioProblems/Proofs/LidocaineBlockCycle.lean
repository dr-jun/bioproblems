import BioProblems.Statements.LidocaineBlockCycle
open BioProblems.Statements.LidocaineBlockCycle

namespace BioProblems.Proofs.LidocaineBlockCycle

/- PMC8274935 · Eqs. (1)–(6), Fig. 6 and restitution discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8274935/ -/
theorem solution_cycle (a d p q x : ℝ) (h : a*d < 1) :
    step a d p q x = x ↔ x = fixed a d p q := by
  unfold step fixed
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro hx <;> linarith

theorem solution_relaxation (a d p q x : ℝ) (h : a*d < 1) (n : ℕ) :
    (step a d p q)^[n] x - fixed a d p q =
      (a*d)^n * (x-fixed a d p q) := by
  have he := (solution_cycle a d p q (fixed a d p q) h).mpr rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_right_comm, ← ih]
    unfold step at he ⊢
    linarith

theorem solution_slope (u v slope : ℝ) (hu : 0 ≤ u) (hv : 0 < v) :
    (0 < u*slope-v*(1-slope) ↔ v/(u+v) < slope) ∧
    (u*slope-v*(1-slope) = 0 ↔ slope = v/(u+v)) := by
  have h : 0 < u+v := by positivity
  rw [div_lt_iff₀ h, eq_div_iff h.ne']
  constructor <;> constructor <;> intro hx <;> linarith

theorem solution_frozen (p q x : ℝ) : step 1 1 p q x = x := by unfold step; ring

end BioProblems.Proofs.LidocaineBlockCycle
