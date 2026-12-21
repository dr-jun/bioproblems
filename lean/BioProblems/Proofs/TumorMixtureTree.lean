import BioProblems.Statements.TumorMixtureTree
open BioProblems.Statements.TumorMixtureTree

namespace BioProblems.Proofs.TumorMixtureTree

/- PPMDP, U, MSAC, MSSC, combinatorial characterization, Appendix thm3 · https://arxiv.org/abs/1604.02605 -/
theorem solution_usage {I : Type} (s : Finset I) (f : I → ℝ) (p : ℝ) :
    (∃ u : ℝ, 0 ≤ u ∧ p = u + ∑ i ∈ s, f i) ↔
    0 ≤ massLeft p (∑ i ∈ s, f i) := by
  unfold massLeft
  constructor
  · rintro ⟨u,hu,h⟩
    linarith
  · intro h
    exact ⟨_,h,by ring⟩

theorem solution_tied_items :
    (∀ n : ℕ, n ≤ 3 → 2*n ≠ 3) ∧
    massLeft 6 (3+3) = 0 ∧ 0 ≤ massLeft 3 2 ∧ 0 ≤ massLeft 2 2 ∧
    0 ≤ massLeft 3 (3/10) ∧ 0 ≤ massLeft (3/10) (2/10) ∧
    0 ≤ massLeft (2/10) (1/10) := by
  constructor
  · omega
  · norm_num [massLeft]

theorem solution_integer_gap (w d : ℤ) (slack : ℝ) (hs : slack < 1)
    (h₁ : (w:ℝ) ≤ d + slack) (h₂ : (d:ℝ) ≤ w + slack) : w = d := by
  have a : (w:ℝ) < (d:ℝ)+1 := by linarith
  have b : (d:ℝ) < (w:ℝ)+1 := by linarith
  have a' : w < d+1 := by exact_mod_cast a
  have b' : d < w+1 := by exact_mod_cast b
  omega

theorem solution_antichain (a b i j e : ℝ)
    (hab : a ≤ b) (hij : i < j) (he : 0 < e) :
    a+e*i < b+e*j ∧ e*(1-j) < e*(1-i) := by
  constructor <;> nlinarith

end BioProblems.Proofs.TumorMixtureTree
