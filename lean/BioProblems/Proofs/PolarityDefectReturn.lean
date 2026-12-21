import BioProblems.Statements.PolarityDefectReturn
open BioProblems.Statements.PolarityDefectReturn

namespace BioProblems.Proofs.PolarityDefectReturn

/- PMC5727141, Eqs. 26–28 and 43–53, Fig. 8, finite Voronoi phase dynamics · https://doi.org/10.1038/s41598-017-17611-8 -/
theorem solution_noise_boundary (d u v : ℝ) (hd : d < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < projected d u v ↔ 0 < u ∨ 0 < v := by
  have p : 0 < 4*Real.pi*(1-d) := mul_pos (by positivity) (by linarith)
  unfold projected
  rw [lt_div_iff₀ p, zero_mul]
  constructor
  · intro h
    by_contra! he
    linarith [he.1, he.2]
  rintro (h|h) <;> linarith

theorem solution_box_hit (err drift r : ℝ) (he : |err| < r/2) (hd : |drift| ≤ r/2) :
    |err+drift| < r := by linarith [abs_add_le err drift]

theorem solution_tail (p : ℝ) (_hp : 0 ≤ p) (hp' : p ≤ 1) (a : ℕ → ℝ)
    (ha : a 0 ≤ 1) (step : ∀ n, a (n+1) ≤ (1-p)*a n) :
    ∀ n : ℕ, a n ≤ (1-p)^n := by
  intro n
  induction n with
  | zero => simpa using ha
  | succ n ih =>
    rw [pow_succ']
    exact (step n).trans (mul_le_mul_of_nonneg_left ih (by linarith))

end BioProblems.Proofs.PolarityDefectReturn
