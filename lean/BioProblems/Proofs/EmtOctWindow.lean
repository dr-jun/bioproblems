import BioProblems.Statements.EmtOctWindow
open BioProblems.Statements.EmtOctWindow

namespace BioProblems.Proofs.EmtOctWindow

/- PMC4694822 · Fig. 2 and stemness window, Supplementary Materials model formulation Eqs. 1–6 and OCT4 activation · https://pmc.ncbi.nlm.nih.gov/articles/PMC4694822/ -/
theorem solution_window (x : ℝ) :
    1/4 ≤ response x ∧ response x ≤ 13/20 ↔
    480^2 ≤ 3*x^2 ∧ 7*x^2 ≤ 13*480^2 := by
  have hd : 0 < 480^2+x^2 := by positivity
  unfold response
  rw [le_div_iff₀ hd, div_le_iff₀ hd]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem solution_integer_window (x : ℕ) :
    1/4 ≤ response x ∧ response x ≤ 13/20 ↔ 278 ≤ x ∧ x ≤ 654 := by
  rw [solution_window]
  norm_cast
  constructor
  · rintro ⟨l,h⟩
    constructor
    · by_contra! hx
      have : x ≤ 277 := by omega
      nlinarith
    · by_contra! hx
      have : 655 ≤ x := by omega
      nlinarith
  · rintro ⟨l,h⟩
    constructor <;> nlinarith

theorem solution_rounding :
    response 277 < 1/4 ∧ 13/20 < response 655 := by norm_num [response]

theorem solution_monotonic {x y : ℝ} (h : 0 ≤ x) (g : x < y) : response x < response y := by
  unfold response
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_lt_sq' (by linarith : -y < x) g]

end BioProblems.Proofs.EmtOctWindow
