import BioProblems.Statements.CombinedTransition
open BioProblems.Statements.CombinedTransition

namespace BioProblems.Proofs.CombinedTransition

/- PMC10652811, Eqs 1–8 and dose scheduling section · https://doi.org/10.1158/2767-9764.crc-23-0257 -/
theorem solution_eliminate (x y f p A B : ℝ) (h : fixed x y f p A B) :
    (1+p*B)*x^2+(1+p-f*(1+A*p*B))*x-f*(1+A*p) = 0 := by
  obtain ⟨h1,h2⟩ := h
  linear_combination (1+x)*h1 - (x-f*A)*h2
theorem solution_unique (x z c d e : ℝ) (hc : 0<c) (he : 0<e) (hx : 0≤x) (hz : 0≤z)
    (h : c*x^2+d*x-e=0) (k : c*z^2+d*z-e=0) : x=z := by
  have a : (x-z)*(c*x*z+e)=0 := by linear_combination z*h-x*k
  exact sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_right (by positivity))
theorem solution_sign (l k s r t : ℝ) (hk : k<l) (hs : 0<s) (hr : r<t) :
    k+(l-k)*r*s < k+(l-k)*t*s :=
  add_lt_add_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr (sub_pos.mpr hk)) hs) _

theorem solution_bliss_example :
    fixed (3/2) 1 1 1 2 1 ∧ fixed 1 1 1 1 1 1 ∧
    (1:ℝ)/(1+3/2)*(1/2) < 1/(1+1)*(1/2) := by norm_num [fixed]

end BioProblems.Proofs.CombinedTransition
