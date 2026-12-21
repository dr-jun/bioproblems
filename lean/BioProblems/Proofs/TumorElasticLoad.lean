import BioProblems.Statements.TumorElasticLoad
open BioProblems.Statements.TumorElasticLoad

namespace BioProblems.Proofs.TumorElasticLoad

/- PMC11643224, Eq. 15, Fig. 8 and Eqs. 63–66, incompressible β=0 · https://pubmed.ncbi.nlm.nih.gov/39679269/ -/
theorem solution_drop (q u : ℝ) (hq : 0 < q) (h : q < u) (hu : u ≤ 1) :
    loadLoss u < loadLoss q := by
  have hp : 0 < u := hq.trans h
  have h1 : q^2 ≤ q := by nlinarith
  have h2 : u^2 ≤ 1 := by nlinarith
  have h3 : 0 < 7*(q+u)-2*q^2*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg q)]
  have hd : loadLoss q-loadLoss u =
      (u-q)*(7*(q+u)-2*q^2*u^2)/(6*q^2*u^2) := by
    unfold loadLoss
    field_simp
    ring
  exact sub_pos.mp (hd.symm ▸ (show 0 < (u-q)*(7*(q+u)-2*q^2*u^2)/(6*q^2*u^2)
    from div_pos (mul_pos (sub_pos.mpr h) h3) (by positivity)))
theorem solution_bounds (q F k c I : ℝ) (hq : 0 < q) (h : q ≤ 1) (hk : 0 < k)
    (hc : 0 < c) (hi : 0 ≤ I) (a : F=k/2-loadLoss q) (b : F=k/2*c^2+I) :
    0 < F ∧ F ≤ k/2 ∧ (F=k/2 ↔ q=1) := by
  have hF : 0 < F := b.symm ▸ add_pos_of_pos_of_nonneg (by positivity) hi
  have hz : loadLoss 1=0 := by norm_num [loadLoss]
  rcases lt_or_eq_of_le h with h|h
  · have hl := solution_drop q 1 hq h le_rfl
    exact ⟨hF,by linarith,iff_of_false (by linarith) h.ne⟩
  · subst q
    exact ⟨hF,by linarith,iff_of_true (by linarith) rfl⟩

end BioProblems.Proofs.TumorElasticLoad
