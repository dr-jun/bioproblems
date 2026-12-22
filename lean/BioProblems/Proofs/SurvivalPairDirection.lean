import BioProblems.Statements.SurvivalPairDirection

noncomputable section
namespace BioProblems.Proofs.SurvivalPairDirection
open BioProblems.Statements.SurvivalPairDirection

theorem solution_flip (u : ℝ) : credit (-u)+credit u=1 := by
  rcases lt_trichotomy u 0 with h|h|h
  · simp [credit, h.ne, not_lt.mpr h.le, h]
  · norm_num [credit,h]
  · simp [credit,h,not_lt.mpr h.le,h.ne']

theorem solution_concordance {ι : Type} (s : Finset ι) (v : ι → ℝ)
    (hs : s.Nonempty) :
    (∑ i ∈ s, credit (-v i))/(s.card:ℝ) = 1-(∑ i ∈ s, credit (v i))/(s.card:ℝ) := by
  have hm : (s.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  have h : (∑ i ∈ s, credit (-v i))+(∑ i ∈ s, credit (v i))=(s.card:ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [solution_flip]
  rw [eq_sub_iff_add_eq,← add_div,h,div_self hm]

theorem solution_fit (a : ℝ) (ha : 0 < a) :
    0 < fit a ∧ fit a < 1 ∧ risk a (fit a) = fit a := by
  have h : fit a < 1 := by
    rw [fit,div_lt_iff₀ (by positivity)]
    linarith
  refine ⟨by unfold fit; positivity,h,?_⟩
  rw [risk,max_eq_right (sub_nonneg.mpr h.le)]
  unfold fit
  field_simp
  ring

theorem solution_unique (a w : ℝ) (ha : 0 < a) (hne : w ≠ fit a) :
    risk a (fit a) < risk a w := by
  rw [(solution_fit a ha).2.2]
  rcases le_total w 1 with hw|hw
  · rw [risk,max_eq_right (sub_nonneg.mpr hw)]
    have e : w^2 + a*(1-w)^2 - fit a = (1+a)*(w-fit a)^2 := by
      unfold fit
      field_simp
      ring
    exact sub_pos.mp (e ▸ (by positivity : 0 < (1+a)*(w-fit a)^2))
  · rw [risk,max_eq_left (sub_nonpos.mpr hw)]
    nlinarith [(solution_fit a ha).2.1]

theorem solution_witness (a : ℝ) (ha : 0 < a) :
    (credit (-(fit a))+credit 0)/2=1/4 ∧ (credit (fit a)+credit 0)/2=3/4 := by
  have hp := (solution_fit a ha).1
  norm_num [credit,hp,hp.ne',not_lt.mpr hp.le]

end BioProblems.Proofs.SurvivalPairDirection
