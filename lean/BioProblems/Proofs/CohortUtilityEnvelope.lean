import BioProblems.Statements.CohortUtilityEnvelope
open BioProblems.Statements.CohortUtilityEnvelope

namespace BioProblems.Proofs.CohortUtilityEnvelope

/- PMC9618213 · Methods ICUR, Results Table 2, Figs 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9618213/ -/
theorem solution_envelope (a b c i j k w : ℝ) :
    (net a i w ≥ net b j w ∧ net a i w ≥ net c k w ↔
      i-j ≤ (a-b)*w ∧ i-k ≤ (a-c)*w) ∧
    (net b j w ≥ net a i w ∧ net b j w ≥ net c k w ↔
      (a-b)*w ≤ i-j ∧ j-k ≤ (b-c)*w) ∧
    (net c k w ≥ net a i w ∧ net c k w ≥ net b j w ↔
      (a-c)*w ≤ i-k ∧ (b-c)*w ≤ j-k) := by
  unfold net; constructor
  · constructor <;> rintro ⟨h,t⟩ <;> constructor <;> linarith
  · constructor <;> constructor <;> rintro ⟨h,t⟩ <;> constructor <;> linarith

theorem solution_discounted (w : ℝ) :
    (net 12.86 7714 w ≥ net 12.30 3217 w ↔ 4497/0.56 ≤ w) ∧
    (net 12.30 3217 w ≥ net 10.92 2781 w ↔ 436/1.38 ≤ w) ∧
    (436/1.38 : ℝ) < 4497/0.56 := by
  unfold net; refine ⟨?_,?_,by norm_num⟩ <;> constructor <;> intro h <;> linarith

theorem solution_undiscounted (w : ℝ) :
    (net 19.25 10748 w ≥ net 18.31 3329 w ↔ 7419/0.94 ≤ w) ∧
    (net 18.31 3329 w ≥ net 15.99 2875 w ↔ 454/2.32 ≤ w) ∧
    (454/2.32 : ℝ) < 7419/0.94 := by
  unfold net; refine ⟨?_,?_,by norm_num⟩ <;> constructor <;> intro h <;> linarith

theorem solution_typo (c e : ℝ) (hc : c ≤ 454.5) (he : 2.325 ≤ e) :
    c/e < 195.5 := by
  apply (div_lt_iff₀ (by linarith : 0 < e)).mpr; linarith

theorem solution_repaired :
    (18.31-15.99 : ℝ) = 2.32 ∧ (195.5 : ℝ) < 454/2.32 ∧
    (454/2.32 : ℝ) < 196.5 ∧ (2542.5 : ℝ) < 4933/1.94 ∧
    (4933/1.94 : ℝ) < 2543.5 ∧ (4933/1.94 : ℝ) ≠ 2545 := by norm_num

end BioProblems.Proofs.CohortUtilityEnvelope
