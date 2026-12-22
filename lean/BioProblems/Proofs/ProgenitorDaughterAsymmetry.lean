import BioProblems.Statements.ProgenitorDaughterAsymmetry
open BioProblems.Statements.ProgenitorDaughterAsymmetry

namespace BioProblems.Proofs.ProgenitorDaughterAsymmetry

/- PMC6146018 · Results, imaging analysis and asymmetry cutoff · https://pmc.ncbi.nlm.nih.gov/articles/PMC6146018/ -/
theorem solution_signed (a b : ℝ) (h : 0 < a+b) :
    1/5 < imbalance a b ↔ 3*b < 2*a := by
  rw [imbalance, lt_div_iff₀ h]
  constructor <;> intro he <;> linarith

theorem solution_symmetric (a b : ℝ) (h : 0 < a+b) :
    1/5 < |imbalance a b| ↔ 3*min a b < 2*max a b := by
  rw [imbalance,abs_div,abs_of_pos h,lt_div_iff₀ h]
  rcases le_total a b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he),min_eq_left he,max_eq_right he]
    constructor <;> intro h1 <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr he),min_eq_right he,max_eq_left he]
    constructor <;> intro h1 <;> linarith

theorem solution_exchange :
    1/5 < imbalance 2 1 ∧ ¬1/5 < imbalance 1 2 ∧
    |imbalance 3 2| = 1/5 ∧ imbalance 2 1 = -imbalance 1 2 := by norm_num [imbalance]

theorem solution_background (a b u : ℝ) (h : 0 < a+b) (hu : 0 ≤ u) :
    1/5 < imbalance (a+u) (b+u) ↔ u < 2*a-3*b := by
  rw [solution_signed _ _ (by linarith)]
  constructor <;> intro h1 <;> linarith

theorem solution_domain (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a+b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    ring

end BioProblems.Proofs.ProgenitorDaughterAsymmetry
