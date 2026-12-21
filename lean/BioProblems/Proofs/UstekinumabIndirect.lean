import BioProblems.Statements.UstekinumabIndirect
open BioProblems.Statements.UstekinumabIndirect

namespace BioProblems.Proofs.UstekinumabIndirect

/- PMC8538292, PK-PD model, parameter table footnote a and simulation endpoints · https://doi.org/10.3390/pharmaceutics13101587 -/
theorem solution_threshold (f y q : ℝ) (hy : y<f) :
    response f y q < 100 ↔ q < (100-y)/(f-y) := by
  unfold response
  rw [lt_div_iff₀ (sub_pos.mpr hy)]
  constructor <;> intro h <;> linarith
theorem solution_composition (f y q p : ℝ) :
    response (response f y q) y p = response f y (p*q) := by unfold response; ring
theorem solution_monotone (x y f q : ℝ) (h : x<y) (hq : q<1) :
    response f x q < response f y q :=
  add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hq)) _

end BioProblems.Proofs.UstekinumabIndirect
