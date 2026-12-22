import BioProblems.Statements.SenescenceGraph
open BioProblems.Statements.SenescenceGraph

namespace BioProblems.Proofs.SenescenceGraph

/- 2406.13889 · Fisher criterion, mutual information, supervised adjacency and eigenvector centrality · https://arxiv.org/src/2406.13889 -/
theorem solution_factor (n : ℕ) (f m x : Fin n → ℝ) (i : Fin n) :
    kernelScore n f m x i = f i * ∑ j, m j*x j := by
  simp [kernelScore,Finset.mul_sum,mul_assoc]
theorem solution_direction (n : ℕ) (f m x : Fin n → ℝ) (l : ℝ) (hl : l ≠ 0)
    (h : ∀ i, kernelScore n f m x i = l*x i) :
    ∃ c : ℝ, ∀ i, x i = c*f i := by
  refine ⟨(∑ j, m j*x j)/l,fun i => ?_⟩
  specialize h i
  rw [solution_factor] at h
  field_simp
  linarith
theorem solution_obstruction (q : ℝ) (hq : 0 < q) :
    9/2*q ≠ 8*q := by linarith
theorem solution_repair (a b p q : ℝ) :
    (a*q+b*p)/2=(b*p+a*q)/2 ∧ ((a*q+b*p)/2=a*q ↔ a*q=b*p) := by
  constructor
  · ring
  constructor <;> intro h <;> linarith
theorem solution_nil (n : ℕ) (f m x : Fin n → ℝ) (h : ∑ j, m j*f j = 0) (i : Fin n) :
    kernelScore n f m (kernelScore n f m x) i = 0 := by
  simp_rw [solution_factor,← mul_assoc,← Finset.sum_mul,h,zero_mul,mul_zero]

end BioProblems.Proofs.SenescenceGraph
