import BioProblems.Statements.ReceptorOccupancyRoot
open BioProblems.Statements.ReceptorOccupancyRoot

namespace BioProblems.Proofs.ReceptorOccupancyRoot

/- PMC9897460 · Fluorescence anisotropy, binding fits and mutant free energy equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC9897460/ -/
theorem solution_feasible (k l t : ℝ) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t) :
    ∃! c, 0 < c ∧ c < min l t ∧ balance k l t c := by
  let f : ℝ → ℝ := fun c => k*c-(l-c)*(t-c)
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 < 0 := by simp [f,mul_pos hl ht]
  have hm : 0 < f (min l t) := by
    rcases le_total l t with h|h
    · simp [min_eq_left h,f,mul_pos hk hl]
    · simp [min_eq_right h,f,mul_pos hk ht]
  obtain ⟨c,⟨hc,hc'⟩,e⟩ := intermediate_value_Icc (le_min hl.le ht.le) hf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f (min l t)) from ⟨h0.le,hm.le⟩)
  have c0 : 0 < c := lt_of_le_of_ne hc (by intro he; exact h0.ne (by rw [← he] at e; exact e))
  have cm : c < min l t := lt_of_le_of_ne hc' (by intro he; rw [← he,e] at hm; exact lt_irrefl _ hm)
  refine ⟨c,⟨c0,cm,(sub_eq_zero.mp e).symm⟩,?_⟩
  rintro z ⟨_,hz,ez⟩
  have hp : 0 < k+l+t-c-z := by linarith [(lt_min_iff.mp cm).1,(lt_min_iff.mp hz).2]
  have prod : (z-c)*(k+l+t-c-z) = 0 := by
    unfold balance at ez
    dsimp [f] at e
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right hp.ne')

theorem solution_two_roots :
    balance 2 2 3 1 ∧ balance 2 2 3 6 ∧ (6:ℝ) > min 2 3 := by norm_num [balance]

theorem solution_inverse (k l t c : ℝ) (hc : 0 < c) :
    balance k l t c ↔ k = ((l-c)*(t-c))/c := by
  rw [eq_div_iff hc.ne',balance,eq_comm]

theorem solution_signal (a b l u v : ℝ) (hl : 0 < l) :
    (b-a)*u/l+a = (b-a)*v/l+a ↔ b=a ∨ u=v := by
  rw [add_left_inj, div_left_inj' hl.ne', ← sub_eq_zero, ← mul_sub, mul_eq_zero,
    sub_eq_zero,sub_eq_zero]

end BioProblems.Proofs.ReceptorOccupancyRoot
