import BioProblems.Statements.RarePopulationLift
open BioProblems.Statements.RarePopulationLift

namespace BioProblems.Proofs.RarePopulationLift

/- PMC5992775 · Product basis definitions, Eqs. 1–9, asynchronous extension and Eq. 10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5992775/ -/
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem solution_split (w : Finset ι → ℝ) (a b : Finset ι) (i : ι) :
    cylinder w a (insert i b) = cylinder w a b - cylinder w (insert i a) b := by
  unfold cylinder
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · simp [Finset.disjoint_insert_left,Finset.insert_subset_iff,hi]
  · simp [Finset.disjoint_insert_left,Finset.insert_subset_iff,hi]

theorem solution_atom (w : Finset ι → ℝ) (a : Finset ι) :
    cylinder w a aᶜ = w a := by
  unfold cylinder
  rw [Finset.sum_eq_single a]
  · have h : Disjoint aᶜ a := by
      exact Finset.disjoint_left.mpr (fun _ hm hn => Finset.mem_compl.mp hm hn)
    simp [h]
  · intro s _ h
    have hx : ¬ (a ⊆ s ∧ Disjoint aᶜ s) := by
      rintro ⟨ha,hd⟩
      apply h
      apply Finset.Subset.antisymm _ ha
      intro i hi
      by_contra hh
      exact Finset.disjoint_left.mp hd (Finset.mem_compl.mpr hh) hi
    rw [if_neg hx]
  · simp

theorem solution_recover (u v : Finset ι → ℝ) (h : moment u = moment v) :
    u = v := by
  have same : ∀ b a : Finset ι, cylinder u a b = cylinder v a b := by
    intro b
    induction b using Finset.induction_on with
    | empty =>
      intro a
      simpa [cylinder,moment] using congrFun h a
    | @insert i b _ ih =>
      intro a
      rw [solution_split,solution_split,ih a,ih (insert i a)]
  funext a
  simpa only [solution_atom] using same aᶜ a

theorem solution_bijective :
    Function.Bijective (transform (ι := ι)) := by
  have inj : Function.Injective (transform (ι := ι)) :=
    fun _ _ h => solution_recover _ _ h
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

theorem solution_all_times {M : Type} [Monoid M] (U V P : M)
    (h : V*U = 1) (n : ℕ) : (U*P*V)^n*U = U*P^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ' P, mul_assoc,ih]
    simp only [mul_assoc,← mul_assoc V U,h,one_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem solution_mixture (P : Module.End ℝ (Finset ι → ℝ))
    (u v : Finset ι → ℝ) (q : ℝ) (n : ℕ) :
    (P^n) (q • u + (1-q) • v) = q • (P^n) u + (1-q) • (P^n) v := by
  rw [map_add,map_smul,map_smul]

theorem solution_joint_jump (a b c d : ℝ) :
    c*d-a*b = b*(c-a)+a*(d-b)+(c-a)*(d-b) := by ring

theorem solution_simultaneous_counter :
    (1:ℝ)*1-0*0 ≠ 0*(1-0)+0*(1-0) := by norm_num

theorem solution_finite_exact (P : Module.End ℝ (Finset ι → ℝ)) :
    ∃ F : Module.End ℝ (Finset ι → ℝ), ∀ n : ℕ, ∀ w : Finset ι → ℝ,
      (F^n) (moment w) = moment ((P^n) w) := by
  let U : Module.End ℝ (Finset ι → ℝ) := transform
  let E := LinearEquiv.ofBijective U solution_bijective
  let V : Module.End ℝ (Finset ι → ℝ) := E.symm.toLinearMap
  have hv : V*U = 1 := by
    apply LinearMap.ext
    intro w
    exact E.symm_apply_apply w
  refine ⟨U*P*V,fun n w => ?_⟩
  exact DFunLike.congr_fun (solution_all_times U V P hv n) w

end BioProblems.Proofs.RarePopulationLift
