import BioProblems.Statements.SpheroidForceBalance
open BioProblems.Statements.SpheroidForceBalance

namespace BioProblems.Proofs.SpheroidForceBalance

/- eq:equilibrium_og, eq:drag, eq:equilibrium, eq:force, eq:loc and both eq:vel, metabolic reactions and sensitivity analyses
   https://arxiv.org/src/2512.15361 -/

theorem solution_drag (p d : ℝ) (hp : 0 ≤ p) (hd : 0 < d) :
    forceResidual 1 0 (drive p) d (drive p/(-d)) > 0 ∧
    forceResidual 1 0 (drive p) d (drive p/d) = 0 := by
  have l : 0 < drive p := by unfold drive; positivity
  unfold forceResidual
  constructor <;> field_simp <;> linarith

theorem solution_neighbor_count (n F L d v : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (forceResidual n F L d v = 0 ↔ v=(F+n*L)/(n*d)) ∧
    forceResidual n F L d ((F+n*L)/d) = (1-n)*(F+n*L) := by
  unfold forceResidual
  constructor
  · rw [eq_div_iff (mul_pos hn hd).ne']
    constructor <;> intro h <;> linarith
  · field_simp
    ring

theorem solution_isolated (L d v : ℝ) (hd : 0 < d) :
    forceResidual 0 0 L d v = 0 ∧ (L-d*v=0 ↔ v=L/d) := by
  simp only [forceResidual,zero_mul,add_zero,eq_div_iff hd.ne']
  exact ⟨trivial, by constructor <;> intro h <;> linarith⟩

theorem solution_pair_cancellation (A B J d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    d*((A+J)/d)+e*((B-J)/e)=A+B := by
  field_simp
  ring

theorem solution_nash_counterexample :
    (0:ℝ)^2 + 0^2 = 0 ∧ ((-1:ℝ)^2 + 1^2)=2 ∧ (1-((2:ℝ)/2))=0 := by
  norm_num

theorem solution_nash (sse sst : ℝ) (he : 0 ≤ sse) (ht : 0 < sst) :
    1-sse/sst ≤ 1 ∧ (1-sse/sst = 1 ↔ sse = 0) := by
  have hp := div_nonneg he ht.le
  exact ⟨by linarith, by rw [sub_eq_self, div_eq_zero_iff]; simp [ht.ne']⟩

theorem solution_rbf_index :
    Real.exp (-1/2) ≠ Real.exp (-1/8) := by
  apply Real.exp_strictMono.injective.ne
  norm_num

theorem solution_kernel_symmetry {n : ℕ} (X Y d : Fin n → ℝ) :
    Real.exp (-(∑ i, (X i-Y i)^2/(2*d i^2))) =
    Real.exp (-(∑ i, (Y i-X i)^2/(2*d i^2))) := by
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end BioProblems.Proofs.SpheroidForceBalance
