import BioProblems.Statements.LiverMotifContrast
open BioProblems.Statements.LiverMotifContrast

namespace BioProblems.Proofs.LiverMotifContrast

/- PMC3985636, Methods, MARA linear model and differential motif activity, Fig. 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3985636/ -/
theorem solution_dual {m n : Type} [Fintype m] [Fintype n]
    (M : n → m → ℝ) (r : n → ℝ) :
    invariantAll M (fun j => ∑ i, r i*M i j) := by
  intro a b h
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i => r i * M i j * b j)]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc, ← Finset.mul_sum, h]

theorem solution_ambiguity {m n : Type} [Fintype m] (M : n → m → ℝ)
    (g h : m → ℝ) (hn : ∀ i, ∑ j, M i j*h j=0)
    (hg : ∑ j, g j*h j ≠ 0) : ¬ invariantAll M g := by
  intro e
  have a := e h (fun _ => 0) (by simpa using hn)
  apply hg
  simpa using a

theorem solution_baseline (c d u v a b z w : ℝ) :
    (u+c+a*z)-(v+c+b*z)-((u+d+a*w)-(v+d+b*w))=(z-w)*(a-b) := by ring

theorem solution_variance {m : Type} [Fintype m] (x y : m → ℝ) :
    (∑ j, (x j-y j)^2)=(∑ j, (x j)^2)+(∑ j, (y j)^2)-2*(∑ j, x j*y j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end BioProblems.Proofs.LiverMotifContrast
