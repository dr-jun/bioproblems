import BioProblems.Statements.HistoricalPlaceboRegion
open BioProblems.Statements.HistoricalPlaceboRegion

namespace BioProblems.Proofs.HistoricalPlaceboRegion

/- PMC13527659 · Non-inferiority hypothesis and identifiability, (1)–(12) and Appendix A.1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13527659/ -/
theorem solution_interval (X H f d lo hi y : ℝ) (hl : lo ≤ hi) (hf : f ≤ 1)
    (hH : H ≤ 0) :
    (∃ l ∈ Set.Icc lo hi, gap X H f d l = y) ↔
      y ∈ Set.Icc (gap X H f d hi) (gap X H f d lo) := by
  have hm : Antitone (gap X H f d) := by
    intro a b hab
    have aux := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr hab)) hH
    unfold gap
    linarith
  constructor
  · rintro ⟨l,⟨h₁,h₂⟩,rfl⟩
    exact ⟨hm h₂, hm h₁⟩
  · exact fun hy => intermediate_value_Icc' hl (show ContinuousOn (gap X H f d) _ by unfold gap; fun_prop) hy
theorem solution_robust (X H f d lo hi : ℝ) (hl : lo ≤ hi) (hf : f ≤ 1)
    (hH : H ≤ 0) :
    (∀ l ∈ Set.Icc lo hi, gap X H f d l < 0) ↔ gap X H f d lo < 0 := by
  refine ⟨fun h => h lo ⟨le_rfl,hl⟩, fun h l hmem => ?_⟩
  exact lt_of_le_of_lt (((solution_interval X H f d lo hi _ hl hf hH).mp
    ⟨l,hmem,rfl⟩).2) h
theorem solution_control (m z W S : ℝ) (hS : 0 < S) :
    (-z*W-m)/S ≤ -z ↔ z*(S-W) ≤ m := by
  rw [div_le_iff₀ hS]
  constructor <;> intro h <;> linarith
theorem solution_fixed (y a : ℝ) (hy : y ≠ 0) : (1+a/y)*y = y+a := by
  field_simp
theorem solution_variance_exception : ((1+(-1/2:ℝ))^2)*4 ≠ 4 := by norm_num
theorem solution_variance (B m a : ℝ) :
    (m+a)^2*B = m^2*B + (2*m*a+a^2)*B := by ring
theorem solution_odem_zero : (1+(0:ℝ))⁻¹ = 1 ∧ (1+(-1:ℝ))=0 := by norm_num
theorem solution_odem_range (l : ℝ) : (0 < 1+l ∧ (1+l)^2 < 1) ↔
    -1 < l ∧ l < 0 := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨by linarith, by nlinarith [sq_nonneg l]⟩
  · rintro ⟨ha,hb⟩
    exact ⟨by linarith, by nlinarith [mul_neg_of_neg_of_pos hb (show 0 < l+2 by linarith)]⟩
theorem solution_odem_variance (l B : ℝ) (hl : -1 < l) :
    ((1+l)⁻¹)^2*(1+l)^2*B=B := by
  have : 0 < 1+l := by linarith
  field_simp

end BioProblems.Proofs.HistoricalPlaceboRegion
