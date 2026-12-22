import BioProblems.Statements.RelapseClockReset
open BioProblems.Statements.RelapseClockReset

namespace BioProblems.Proofs.RelapseClockReset

/- PMC6647838, Methods, transition probabilities, all 23 displays and Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6647838/ -/
theorem solution_successor (stay cancer other localR distant childL childD : ℝ)
    (h : stay+cancer+other+localR+distant=1) (hl : childL=1) (hd : childD=1) :
    partitionMass stay cancer other localR distant childL childD = 1 := by
  simp [partitionMass,hl,hd,h]

theorem solution_full_paths (sL sD sC sO lD lC lO dC dO : ℝ) :
    let d := (1-dC-dO)+dC+dO
    let l := (1-lC-lO-lD)+lC+lO+lD*d
    partitionMass (1-sL-sD-sC-sO) sC sO sL sD l d=1 := by
  dsimp [partitionMass]
  ring

theorem solution_reset_mixture {ι : Type} (I : Finset ι) (p q r w : ι → ℝ)
    (h : ∀ i ∈ I, p i + q i + r i = 1) :
    (∑ i ∈ I, w i * p i) + (∑ i ∈ I, w i * q i) + (∑ i ∈ I, w i * r i) =
    ∑ i ∈ I, w i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_add, ← mul_add, h i hi, mul_one]

theorem solution_competing_gap (a c t : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : 0 < t) :
    a*Real.exp (-(a+c)*t) < a*Real.exp (-a*t) := by
  apply mul_lt_mul_of_pos_left _ ha
  apply Real.exp_lt_exp.mpr
  nlinarith [mul_pos hc ht]

end BioProblems.Proofs.RelapseClockReset
