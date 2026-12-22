import BioProblems.Statements.ProtrusionCycleSpeed

noncomputable section
namespace BioProblems.Proofs.ProtrusionCycleSpeed
open BioProblems.Statements.ProtrusionCycleSpeed

theorem solution_cycles (p u v w : ℝ) (hp : 0 ≤ p) :
    meanV p u v w = u + (60*v+20*w-80*u)*rate p := by
  unfold meanV rate
  have : 0 < p+80 := by linarith
  field_simp
  ring
theorem solution_phase (p q u v w : ℝ) (hp : 0 ≤ p) (hq : p<q) :
    meanV p u v w < meanV q u v w ↔ 60*v+20*w < 80*u := by
  unfold meanV
  have h : 0 < q := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_lt_mul_iff_right₀ (sub_pos.mpr hq) (b := 60*v+20*w) (c := 80*u)]
  constructor <;> intro g <;> linarith
theorem solution_frequency (p q : ℝ) (hp : 0 ≤ p) (hq : p<q) :
    rate q < rate p := one_div_lt_one_div_of_lt (by linarith) (by linarith)
theorem solution_varying (p q x y : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    x/(p+80) < y/(q+80) ↔ x*(q+80) < y*(p+80) :=
  div_lt_div_iff₀ (by positivity) (by positivity)
theorem solution_same_frequency :
    meanV 120 2 1 1 ≠ meanV 120 1 1 1 := by norm_num [meanV]

end BioProblems.Proofs.ProtrusionCycleSpeed
