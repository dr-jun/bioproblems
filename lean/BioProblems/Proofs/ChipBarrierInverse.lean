import BioProblems.Statements.ChipBarrierInverse
open BioProblems.Statements.ChipBarrierInverse

namespace BioProblems.Proofs.ChipBarrierInverse

/- PMC8169959 · Fig. 1D and Methods, apparent permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC8169959/ -/
theorem solution_recover (q i a p : ℝ) (hq : 0 < q) (hi : 0 < i) (ha : 0 < a) :
    apparent q i (p*i*a/q) a = p := by unfold apparent; field_simp

theorem solution_exchange (q i j a c : ℝ) (hc : 0 < c) :
    apparent (q*c) i (j/c) a = apparent q i j a := by
  unfold apparent
  congr 1
  field_simp

theorem solution_family (p t : ℝ)  :
    barrierSeries (p/t) (p/(1-t)) = p := by
  unfold barrierSeries
  rw [one_div_div, one_div_div, ← add_div]
  have e : t+(1-t) = 1 := by ring
  rw [e, one_div_one_div]

theorem solution_two_barriers :
    barrierSeries 2 2 = 1 ∧ barrierSeries 4 (4/3) = 1 := by norm_num [barrierSeries]

end BioProblems.Proofs.ChipBarrierInverse
