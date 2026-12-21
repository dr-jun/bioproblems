import BioProblems.Statements.AngiogenicOrbit
open BioProblems.Statements.AngiogenicOrbit

namespace BioProblems.Proofs.AngiogenicOrbit

/- NC, bdry_nc, bdry_derivative_nc, thm_NC, NP, zeroth and thm_NP
   https://arxiv.org/src/1903.04372 -/

theorem solution_barrier (s e n q : ℝ) (hn : 0 < n) (h : q < s)
    (h0 : gap s e n q = 0) : gapRate s e n q < 0 := by
  simp only [gapRate,h0,zero_div,mul_zero,sub_zero]
  exact mul_neg_of_pos_of_neg hn (sub_neg.mpr h)

theorem solution_endpoints (s e n q : ℝ) (h : n*(q-s) = 0)
    (g : gap s e n q = 0) (he : 0 < e) (hs : 0 < s) (hq : 0 ≤ q) :
    (n = 0 ∧ q = 0) ∨ (n = (1+e)*s^2 ∧ q = s) := by
  unfold gap at g
  rcases mul_eq_zero.mp h with hn | hv
  · left
    refine ⟨hn,?_⟩
    by_contra hne
    nlinarith [mul_pos hs (lt_of_le_of_ne hq (Ne.symm hne)),mul_nonneg he.le (sq_nonneg q)]
  · have hqs := sub_eq_zero.mp hv
    rw [hqs] at g
    exact Or.inr ⟨by linarith,hqs⟩

theorem solution_reconstruction (s e n q : ℝ) (he : 0 < e) :
    -s*q-e*(gap s e n q/e+q^2) = -n := by
  unfold gap
  field_simp
  ring

end BioProblems.Proofs.AngiogenicOrbit
