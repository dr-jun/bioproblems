import BioProblems.Statements.OccupancyMassBalance
open BioProblems.Statements.OccupancyMassBalance

namespace BioProblems.Proofs.OccupancyMassBalance

/- Cellular drug biodistribution, Eq. (1), Fig. 1 and 2, derivation from total and free target.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8114878.1/PMC8114878.1.xml -/

theorem solution_bound_unique {T D k b c : ℝ} (hk : 0 ≤ k)
    (hb : Physical T D k b) (hc : Physical T D k c) : b=c := by
  obtain ⟨_,h1,h2,h3⟩ := hb
  obtain ⟨_,h4,h5,h6⟩ := hc
  have hf : (b-c)*(T+D+k-b-c)=0 := by linear_combination h6 - h3
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  · linarith

theorem solution_inverse {T k F D : ℝ} (h : 0 < F) :
    F*(D-(T-F))=k*(T-F) ↔ D=(T/F-1)*k+(T-F) := by
  constructor
  · intro he
    field_simp
    linarith
  · intro he
    rw [he]
    field_simp
    ring

theorem solution_feasible_iff {T F k : ℝ} (ht : 0 < T) (hk : 0 < k) :
    (∃ D, Physical T D k (T-F)) ↔ 0 < F ∧ F ≤ T := by
  constructor
  · rintro ⟨D,h0,h1,_,h2⟩
    refine ⟨?_,by linarith⟩
    by_contra! hf
    have he : F=0 := by linarith
    rw [he] at h2
    linarith [mul_pos hk ht]
  · rintro ⟨hf,hu⟩
    have h := sub_nonneg.mpr hu
    refine ⟨k*(T-F)/F+(T-F), h, by linarith, le_add_of_nonneg_left (by positivity), ?_⟩
    rw [sub_sub_cancel,add_sub_cancel_right]
    field_simp

theorem solution_no_calibration :
    Physical 2 2 1 1 ∧ Physical 3 4 1 2 := by norm_num [Physical]

end BioProblems.Proofs.OccupancyMassBalance
