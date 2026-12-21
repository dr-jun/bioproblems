import BioProblems.Statements.ChemotaxisCone
open BioProblems.Statements.ChemotaxisCone

namespace BioProblems.Proofs.ChemotaxisCone

/- arXiv:1904.00088, CI1, CR1, BPRW3, CIapprox, CRapprox, Methods right boundary · https://arxiv.org/abs/1904.00088 -/
theorem solution_boundary (b m : ℝ) (hb : 0 ≤ b) :
    Admissible b m ↔ b ≤ m := by
  constructor
  · intro h
    linarith [h (-1) m le_rfl le_rfl]
  intro h c k hc hk
  nlinarith

theorem solution_harmonic (z ψ r : ℝ) (hp : 0 ≤ ψ) (hb : 2*z ≤ 1-ψ)
    (hr : r ≤ 1/2) : z+ψ*r ≤ 1/2 := by nlinarith

theorem solution_joint (n : ℕ) (w c d : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hc : ∀ i, c i ≤ 1) (hd : ∀ i, d i ≤ 1) :
    (∑ i, w i*c i)+(∑ i, w i*d i) ≤ 1 + ∑ i, w i*c i*d i := by
  conv_rhs => lhs; rw [← hs]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hc i)) (sub_nonneg.mpr (hd i)))]

theorem solution_two_steps (c s d t : ℝ) (h : c^2+s^2=1) (g : d^2+t^2=1) :
    (c*d-s*t)^2+(s*d+c*t)^2=1 ∧ (c*d+s*t)^2+(s*d-c*t)^2=1 ∧
    (c*d-s*t)+(c*d+s*t)=2*d*c ∧ (s*d+c*t)+(s*d-c*t)=2*d*s := by
  have e : (c^2+s^2)*(d^2+t^2)=1 := by rw [h,g,mul_one]
  refine ⟨?_,?_,by ring,by ring⟩ <;> linear_combination e

end BioProblems.Proofs.ChemotaxisCone
