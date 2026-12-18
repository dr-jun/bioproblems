import BioProblems.Statements.DispersionFlowIdentification

open BioProblems.Statements.DispersionFlowIdentification

/- Step 1, Eqs. (1)–(9), Fig. 2 and Step 2 design
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6156772.1/PMC6156772.1.xml -/
namespace BioProblems.Proofs.DispersionFlowIdentification
noncomputable section

theorem solution_strict (e a b : ℝ) (he : 0 < e) (ha : e ≤ a) (hb : 0 < b) :
 slopeNumerator e a b < 0 := by
 unfold slopeNumerator
 nlinarith [mul_pos hb he, mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr ha)]

theorem solution_union_step (e a p : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (hp : 0 ≤ p) :
 1 - (1-e)*(1-p) ≤ a+p := by nlinarith [mul_nonneg he hp]

theorem solution_recovery (q q' x x' e : ℝ) (hq : q ≠ 0) (he : e ≠ 0)
 (h : q*e=q'*e) (hr : x*q'=x'*q) : q=q' ∧ x=x' := by
 have v := mul_right_cancel₀ he h
 subst q'
 exact ⟨rfl, mul_right_cancel₀ hq hr⟩

theorem solution_identifiable (E F : ℝ → ℝ)
 (hr : StrictAntiOn (fun r => F r / E r) (Set.Ioi 0))
 (x y q p : ℝ) (hx : 0 < x) (hy : 0 < y) (hq : 0 < q) (hp : 0 < p)
 (he : 0 < E (x/q)) (h : q*E (x/q) = p*E (y/p))
 (k : q*F (x/q) = p*F (y/p)) : q=p ∧ x=y := by
 have hc : F (x/q) / E (x/q) = F (y/p) / E (y/p) := by
   rw [← mul_div_mul_left (F (x/q)) (E (x/q)) hq.ne', k, h, mul_div_mul_left _ _ hp.ne']
 have hr' : x/q=y/p := hr.injOn (div_pos hx hq) (div_pos hy hp) hc
 rw [← hr'] at h
 exact solution_recovery q p x y (E (x/q)) hq.ne' he.ne' h ((div_eq_div_iff hq.ne' hp.ne').mp hr')

theorem solution_ratio (u v e f : ℝ) (hu : 0 < e) (hv : 0 < f)
 (h : u*f < v*e) : u/e < v/f := (div_lt_div_iff₀ hu hv).mpr h

end
end BioProblems.Proofs.DispersionFlowIdentification
