import BioProblems.Statements.NutrientEntropyWindow
open BioProblems.Statements.NutrientEntropyWindow

namespace BioProblems.Proofs.NutrientEntropyWindow

/- Flog, hp:h, hp:alpha, hp:b, CH1w–brinkw, teo:main and teo:main2 · https://arxiv.org/abs/2411.12505 -/
theorem solution_threshold (p : ℝ) (h : p≤2) :
    1<exponent p ↔ 12/11<p := by
  rw [exponent,lt_div_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith
theorem solution_darcy (q : ℝ) (h : q≤2) :
    2<3*q/(3-q) ↔ 6/5<q := by
  rw [lt_div_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith
theorem solution_interior (z h l y : ℝ) (hz : 0≤z) (hu : z≤1)
    (hy : |y|<1) (hh : |h|<l) (hl : 0<l) : |z*y+(1-z)*(h/l)| < 1 := by
  have hn : 0≤1-z := by linarith
  have ht : |h/l|<1 := by rw [abs_div,abs_of_pos hl]; exact (div_lt_one hl).mpr hh
  have a := abs_lt.mp hy
  have b := abs_lt.mp ht
  rw [abs_lt]
  by_cases hx : z=0
  · simpa [hx] using b
  · have hp : 0<z := lt_of_le_of_ne hz (Ne.symm hx)
    constructor
    · nlinarith [mul_lt_mul_of_pos_left a.1 hp,mul_le_mul_of_nonneg_left b.1.le hn]
    · nlinarith [mul_lt_mul_of_pos_left a.2 hp,mul_le_mul_of_nonneg_left b.2.le hn]
theorem solution_flux (x g p u v : ℝ) (h : x*g=1) :
    x*(g*u-p*v)=u-p*x*v := by linear_combination u*h

end BioProblems.Proofs.NutrientEntropyWindow
