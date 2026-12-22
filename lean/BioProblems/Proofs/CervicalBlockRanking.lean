import BioProblems.Statements.CervicalBlockRanking

noncomputable section
namespace BioProblems.Proofs.CervicalBlockRanking
open BioProblems.Statements.CervicalBlockRanking

theorem solution_scores :
    lungScore 292 206 121 2308 14 = 32 ∧ lungScore 264 206 133 2454 13 = 31 ∧
    lungScore 313 224 132 2299 15 = 31 := by decide

theorem solution_choice (i : ℕ) (h : i = 0 ∨ i = 1 ∨ i = 2) :
    (30 < (if i=0 then 32 else 31) ∧
      15 ≤ (if i=0 then 14 else if i=1 then 13 else 15)) ↔ i=2 := by
  rcases h with rfl|rfl|rfl <;> decide

theorem solution_conformity (x a b : ℝ) (hx : 0≤x) (ha : 0<a) (hb : 0<b)
    (hu : x≤a) (hv : x≤b) : x^2/(a*b) ≤ 1 := by
  rw [div_le_iff₀ (by positivity : 0<a*b),one_mul,sq]
  exact mul_le_mul hu hv hx ha.le

theorem solution_spinal_and_time :
    (494:ℕ)<520 ∧ 56-49<10 ∧ 479<494 ∧ 313<480 ∧ 224<394 ∧ 132<160 ∧ 71<96 := by decide

end BioProblems.Proofs.CervicalBlockRanking
