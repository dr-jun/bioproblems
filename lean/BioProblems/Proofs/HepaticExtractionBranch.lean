import BioProblems.Statements.HepaticExtractionBranch
open BioProblems.Statements.HepaticExtractionBranch

namespace BioProblems.Proofs.HepaticExtractionBranch

/- PMC12151198 · In vitro clearance, equations (1)–(11), Table of hepatic clearance predictions · https://pmc.ncbi.nlm.nih.gov/articles/PMC12151198/ -/
theorem solution_physical {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    0 < liver q a ∧ liver q a < q ∧ liver q a < a := by
  unfold liver
  rw [div_lt_iff₀ (by positivity : 0 < q+a), div_lt_iff₀ (by positivity : 0 < q+a)]
  exact ⟨by positivity,by nlinarith,by nlinarith⟩

theorem solution_minus {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    (a < q → a*q/(a-q)<0) ∧ (a=q → a-q=0) ∧ (q < a → q < a*q/(a-q)) := by
  refine ⟨fun h => div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h),
    fun h => sub_eq_zero.mpr h,?_⟩
  intro h
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  nlinarith

theorem solution_counter :
    (1:ℝ)*2/(1-2) = -2 ∧ (2:ℝ)*1/(2-1) > 1 ∧ (1:ℝ)-1=0 := by norm_num

theorem solution_inverse {q a c : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hc : c < q) :
    liver q a=c ↔ a=q*c/(q-c) := by
  rw [liver,div_eq_iff (by positivity : q+a ≠ 0),eq_div_iff (sub_pos.mpr hc).ne']
  constructor <;> intro h <;> linarith

theorem solution_binds {q a b c : ℝ} (hq : 0 < q) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 < c) :
    liver q (a*b/c) < liver q a ↔ b < c := by
  unfold liver
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have eq : q*a*(q+a*b/c) - q*(a*b/c)*(q+a) = q^2*a*(c-b)/c := by field_simp; ring
  rw [← sub_pos,eq,div_pos_iff_of_pos_right hc,mul_pos_iff_of_pos_left (by positivity),sub_pos]

theorem solution_slope {k : ℝ} (hk : k < 0) :
    Real.log 2/k < 0 ∧ 0 < Real.log 2/(-k) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨div_neg_of_pos_of_neg h hk,div_pos h (neg_pos.mpr hk)⟩

end BioProblems.Proofs.HepaticExtractionBranch
