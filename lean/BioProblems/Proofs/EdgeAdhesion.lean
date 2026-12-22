import BioProblems.Statements.EdgeAdhesion
open BioProblems.Statements.EdgeAdhesion

namespace BioProblems.Proofs.EdgeAdhesion

/- 2603.04170 · adhesion force, edge length rate and adhesion vertex force · https://arxiv.org/src/2603.04170 -/
theorem solution_pair (q l x y a b c d : ℝ) :
    let u := x*(a-c)+y*(b-d)
    (-q*l*u*x)*a + (-q*l*u*y)*b + (q*l*u*x)*c + (q*l*u*y)*d = power q l u := by
  simp only [power]; ring
theorem solution_network (n : ℕ) (q l v : Fin n → ℝ) (hq : ∀ i, 0 ≤ q i) (hl : ∀ i, 0 ≤ l i) :
    (∑ i, power (q i) (l i) (v i)) ≤ 0 ∧
    ((∑ i, power (q i) (l i) (v i)) = 0 ↔ ∀ i, q i=0 ∨ l i=0 ∨ v i=0) := by
  have h : ∀ i ∈ Finset.univ, power (q i) (l i) (v i) ≤ 0 := by
    intro i _
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hq i)) (hl i)) (sq_nonneg _)
  refine ⟨Finset.sum_nonpos h,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonpos h]
  simp [power,or_assoc]
theorem solution_transverse (q l x y t : ℝ) : power q l (x*(-t*y)+y*(t*x)) = 0 := by
  unfold power; ring
theorem solution_collapse (q v : ℝ) :
    Filter.Tendsto (fun l => power q l v) (nhds 0) (nhds 0) := by
  have h : Continuous (fun l => power q l v) := by unfold power; fun_prop
  simpa [power] using h.tendsto 0

end BioProblems.Proofs.EdgeAdhesion
