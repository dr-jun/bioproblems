import Mathlib

namespace BioProblems.Statements.RarePopulationLift

/- PMC5992775 · Product basis definitions, Eqs. 1–9, asynchronous extension and Eq. 10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5992775/ -/
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def moment (w : Finset ι → ℝ) (a : Finset ι) :=
  ∑ s : Finset ι, if a ⊆ s then w s else 0

noncomputable def cylinder (w : Finset ι → ℝ) (a b : Finset ι) :=
  ∑ s : Finset ι, if a ⊆ s ∧ Disjoint b s then w s else 0

noncomputable def transform : (Finset ι → ℝ) →ₗ[ℝ] (Finset ι → ℝ) where
  toFun := moment
  map_add' := by
    intro x y
    ext a
    simp only [moment,Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp
  map_smul' := by
    intro c x
    ext a
    simp only [moment,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    split <;> simp

theorem nonvacuous :
    moment (fun s : Finset Bool => if s = {true} then (1:ℝ)/1000 else 0) {true} =
      1/1000 := by
  unfold moment
  rw [Finset.sum_eq_single ({true} : Finset Bool)]
  · simp
  · intro s _ h
    simp [h]
  · simp

end BioProblems.Statements.RarePopulationLift
