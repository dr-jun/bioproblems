import BioProblems.Statements.BachCuspOrientation
open BioProblems.Statements.BachCuspOrientation

namespace BioProblems.Proofs.BachCuspOrientation

/- Metastatic cell transition ODE, five-equation cusp test, Fig. 9 and Appendix B
   https://arxiv.org/src/2203.15888 -/

theorem solution_reduction (x r k : ℝ) (hx : 0 < x) (hr : 0 < r) (hk : 0 < k) :
    (1/50 + (20-1/50)*k^3/(k^3+x^3) - x -
      200*x*(1000/((1+200*x)*(1+32*r^5*(1+x)^5))) = 0) ↔ polynomial x r k = 0 := by
  unfold polynomial
  have hd : 0 < k^3+x^3 := by positivity
  have he : 0 < 1+32*r^5*(1+x)^5 := by positivity
  have hf : 0 < 1+200*x := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_unfolding (a b c d z : ℝ) (ha : 0 < a)
    (h : b*c < a*d) (hz : z < 0) :
    0 < c*(-b/a)+d ∧ z*(a*d-b*c) < 0 := by
  constructor
  · have hh : -(c * -b / a) < d := by
      rw [← neg_div, div_lt_iff₀ ha]
      linarith
    rw [← mul_div_assoc]
    linarith
  · exact mul_neg_of_neg_of_pos hz (sub_pos.mpr h)

theorem solution_stability_minor (r x l d : ℝ) (hr : 0<r) (hx : 0<x)
    (hl : 0<l) (hd : 0<d) :
    0 < r*(1+200*x+d+200*l)+(1+200*x)*(d+200*l)-200*x*(200*l) := by
  ring_nf
  positivity

end BioProblems.Proofs.BachCuspOrientation
