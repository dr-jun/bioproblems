import BioProblems.Statements.FibrosisWoundClosure
open BioProblems.Statements.FibrosisWoundClosure

namespace BioProblems.Proofs.FibrosisWoundClosure

/- PMC12445294 · Wound area analysis at 0, 12, 24, 36, 48 h and migration results · https://pmc.ncbi.nlm.nih.gov/articles/PMC12445294/ -/
theorem solution_counter (a : ℝ) (ha : 0 < a) :
    areaLeft a a = 100 ∧ closurePct a a = 0 ∧ areaLeft 0 a = 0 ∧ closurePct 0 a = 100 := by
  simp [areaLeft,closurePct,ha.ne']

theorem solution_composition (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    closurePct c a = closurePct b a + areaLeft b a * closurePct c b/100 := by
  unfold areaLeft closurePct
  field_simp
  ring

theorem solution_reversal (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    closurePct x a < closurePct y b ↔ areaLeft y b < areaLeft x a := by
  rw [closurePct,closurePct,areaLeft,areaLeft,div_lt_div_iff₀ ha hb,div_lt_div_iff₀ hb ha]
  constructor <;> intro h <;> nlinarith

theorem solution_change (x y a : ℝ) (ha : 0 < a) :
    closurePct y a-closurePct x a = 100*(x-y)/a ∧
    (closurePct y a < 0 ↔ a < y) := by
  unfold closurePct
  constructor
  · field_simp
    ring
  · rw [div_lt_iff₀ ha]
    constructor <;> intro h <;> linarith

end BioProblems.Proofs.FibrosisWoundClosure
