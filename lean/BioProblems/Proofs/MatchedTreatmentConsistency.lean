import BioProblems.Statements.MatchedTreatmentConsistency

namespace BioProblems.Proofs.MatchedTreatmentConsistency

/- PMC10946973 · §§2.1–2.3, multiple imputation, §4 Application and Figure 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10946973/ -/
open BioProblems.Statements.MatchedTreatmentConsistency

theorem solution_consistency_counter :
    target 3 1 = 1/4 ∧ paired 3 1 1 7 = 1/2 ∧ paired 3 1 1 7 ≠ target 3 1 := by
  norm_num [target,paired]

theorem solution_every_size (n : ℝ) (hn : 0 < n) :
    paired (3*n) n n (7*n) - target (3*n) n = 1/4 := by
  unfold paired target
  rw [min_eq_right (by linarith : n ≤ 3*n),min_eq_left (by linarith : n ≤ 7*n)]
  field_simp
  ring

theorem solution_consistent_iff (h l u v : ℝ) (ha : 0 < u+v) (hb : 0 < h+l) :
    target u v = target h l ↔ v*h=l*u := by
  unfold target
  rw [div_eq_div_iff ha.ne' hb.ne']
  constructor <;> intro e <;> nlinarith

theorem solution_no_reuse_limit (h l c d : ℕ → ℝ)
    (ah : Filter.Tendsto h Filter.atTop (nhds (3/12:ℝ)))
    (al : Filter.Tendsto l Filter.atTop (nhds (1/12:ℝ)))
    (ac : Filter.Tendsto c Filter.atTop (nhds (1/12:ℝ)))
    (ad : Filter.Tendsto d Filter.atTop (nhds (7/12:ℝ))) :
    Filter.Tendsto (fun n => paired (h n) (c n) (l n) (d n) - target (h n) (l n))
      Filter.atTop (nhds (1/4:ℝ)) := by
  have a := ah.min ac
  have b := al.min ad
  have t := (b.div (a.add b) (by norm_num)).sub (al.div (ah.add al) (by norm_num))
  norm_num at t
  exact t

theorem solution_full_matching (u : ℝ) (h : u ≤ 1) : 3/4 ≤ 1-u/4 := by linarith

theorem solution_reweight (t c : ℝ) (ht : 0 < t) (hc : 0 < c) :
    c*score t c/(1-score t c)=t := by
  have h : 1-score t c = c/(t+c) := by unfold score; field_simp; ring
  rw [h]
  unfold score
  field_simp

theorem solution_counter_variance : (1:ℝ)+(1+1/2)*0-(1+1/2)*2 < 0 := by norm_num

end BioProblems.Proofs.MatchedTreatmentConsistency
