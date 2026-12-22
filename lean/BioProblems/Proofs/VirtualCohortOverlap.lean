import BioProblems.Statements.VirtualCohortOverlap
open BioProblems.Statements.VirtualCohortOverlap

namespace BioProblems.Proofs.VirtualCohortOverlap

/- PMC10250344, virtual patient selection, equations (1)–(4), Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10250344/ -/
theorem solution_admissible (b p q : ℝ) (hq : 0<q) :
    accept b p q ≤ 1 ↔ b*p ≤ q := by
  unfold accept
  rw [div_le_iff₀ hq,one_mul]

theorem solution_unique (a b p q : ℝ) (hq : 0<q) :
    q*a=b*p ↔ a=accept b p q := by
  unfold accept
  rw [eq_div_iff hq.ne', mul_comm q a]

theorem solution_law {ι : Type} (I : Finset ι) (p q : ι → ℝ) (b : ℝ)
    (h : ∀ i ∈ I, q i=0 → p i=0) :
    (∑ i ∈ I, q i*accept b (p i) (q i))=b*∑ i ∈ I, p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : q i=0
  · simp [hz,h i hi hz]
  · unfold accept
    field_simp

theorem solution_hole (a b p : ℝ) (hb : 0<b) (hp : 0<p) :
    (0:ℝ)*a ≠ b*p := by rw [zero_mul]; exact (mul_pos hb hp).ne

theorem solution_clipped :
    1 < accept 1 (3/4) (1/4) ∧
    min (1:ℝ) (accept 1 (3/4) (1/4))*(1/4) /
      (min 1 (accept 1 (3/4) (1/4))*(1/4) + min 1 (accept 1 (1/4) (3/4))*(3/4)) = 1/2 ∧
    (1:ℝ)/2 ≠ 3/4 := by norm_num [accept,min_def]

end BioProblems.Proofs.VirtualCohortOverlap
