import BioProblems.Statements.MarrowTransportReturn

open BioProblems.Statements.MarrowTransportReturn

/- Approximations 3–4, prop:steady, prop:steady3, prop:bound, prop:Zero and eq:lambda
   https://arxiv.org/src/0909.0637 -/
namespace BioProblems.Proofs.MarrowTransportReturn
noncomputable section

theorem solution_adjoint (a b r c p f m : ℝ) :
 transport a b r c p f m =
 (p-1)*f+(a-r)*(1-c)*m := by unfold transport; ring

theorem solution_decay (p f a r c m : ℝ) (hp : p ≤ 1) (hf : 0 ≤ f)
 (ha : a < r) (hc : c < 1) (hm : 0 < m) :
 (p-1)*f+(a-r)*(1-c)*m < 0 := by
 exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf)
  (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hm)

theorem solution_return (b r v t : ℝ) (ht : 0 < t) :
 (v+t*(b*r-v) > v) ↔ b*r > v := by
 constructor
 · intro h
   by_contra! hh
   linarith [mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr hh)]
 · intro h
   linarith [mul_pos ht (sub_pos.mpr h)]

end
end BioProblems.Proofs.MarrowTransportReturn
