import BioProblems.Statements.EpoWindow
open BioProblems.Statements.EpoWindow

/- Eqs. (1)–(4), Lemma 1, (19)–(25), Theorem 1, Remark 2, NMPC.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6858911.1/PMC6858911.1.xml -/
namespace BioProblems.Proofs.EpoWindow
noncomputable section

theorem solution_switch (V k z u v : ℝ) (h : 0 < V) :
    rate V k z u = rate V k z v ↔ u = v := by
  simp [rate, div_left_inj' h.ne']
theorem solution_convex (a x y t : ℝ) (ha : 0 < a) (h : x ≠ y)
    (ht : 0 < t) (hu : t < 1) :
    penalty a (t*x+(1-t)*y) < t*penalty a x+(1-t)*penalty a y := by
  unfold penalty
  have hp := mul_pos (mul_pos (mul_pos ha ht) (sub_pos.mpr hu))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  linarith
theorem solution_grid (n : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (J : (Fin n → ℝ) → ℝ)
    (hc : ContinuousOn J (Set.Icc 0 (fun _ => M))) :
    ∃ u ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => M),
      ∀ v ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => M), J u ≤ J v := by
  exact isCompact_Icc.exists_isMinOn ⟨0,le_rfl,fun _ => hm⟩ hc
theorem solution_index (n : ℕ) : n ∈ Finset.range (n+1) ∧ n ∉ Finset.range n := by
  simp
theorem solution_reconstruct (n : ℕ) (v : Fin n → ℝ) :
    (∑ j : Fin n, v j) = ∑ j ∈ Finset.range n, (if h : j < n then v ⟨j,h⟩ else 0) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < n then v ⟨j,h⟩ else 0) n]
  simp
theorem solution_ordering :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0,0;1,0]
    (1+B)*(1+A) ≠ 1+(A+B)+(1/2:ℝ) • (A+B)^2 := by
  intro A B h
  have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [A,B,Matrix.mul_apply,Fin.sum_univ_two,pow_two] at h0

end
end BioProblems.Proofs.EpoWindow
