import BioProblems.Statements.AlkaloidExposurePooling
open BioProblems.Statements.AlkaloidExposurePooling

namespace BioProblems.Proofs.AlkaloidExposurePooling

/- PMC6155683, sections 2.4 and 3.9, Eqs. (1)–(2), Tables 1, 3, 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6155683/ -/
theorem solution_mean (A Q N V : ℝ) (ha : 0<A) (hn : 0<N) (hv : N*Q-A^2=V)
    (h : 0≤V) : exposure A Q-A/N=V/(A*N) ∧ A/N≤exposure A Q := by
  unfold exposure
  constructor
  · rw [←hv]; field_simp
  · rw [div_le_div_iff₀ hn ha]; nlinarith

theorem solution_bounds (A Q x y : ℝ) (ha : 0<A) :
    x≤exposure A Q ∧ exposure A Q≤y ↔ x*A≤Q ∧ Q≤y*A := by
  unfold exposure
  rw [le_div_iff₀ ha,div_le_iff₀ ha]

theorem solution_adding (A Q x : ℝ) (ha : 0<A) (hx : 0<x) :
    exposure (A+x) (Q+x^2) < exposure A Q ↔ x < exposure A Q := by
  unfold exposure
  rw [div_lt_div_iff₀ (by positivity) ha,lt_div_iff₀ ha]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hx.le
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h hx]

theorem solution_noncommuting :
    (exposure 1 1+exposure 3 9)/2 ≠ exposure 2 ((1+9)/2) := by norm_num [exposure]

theorem solution_gap :
    76865+5< (79050:ℕ) ∧ 10086+4<(11378:ℕ) ∧ 64061+3<(64106:ℕ) ∧ 36700+3<(36820:ℕ) := by decide

end BioProblems.Proofs.AlkaloidExposurePooling
