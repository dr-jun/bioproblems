import BioProblems.Statements.OrganoidPatternSpectrum

open BioProblems.Statements.OrganoidPatternSpectrum

/- P1 and P2, nondimensional second phase, both pattern theorems and stability appendix
   https://arxiv.org/src/2007.12454 -/
namespace BioProblems.Proofs.OrganoidPatternSpectrum
noncomputable section

theorem solution_obstruction (m d w : ℝ) (hm : 0 < m) (hd : 0<d) (hw : 0<w) :
    drugRate m d w < 0 ∧ drugRate m 0 w=0 := by
  unfold drugRate
  exact ⟨div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hw) hm,by simp⟩

theorem solution_discrete (D r s q : ℝ) (hq : 0<q) :
    detMode D r s q < 0 ↔ D+r+D*q+r/q<s := by
  unfold detMode
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem solution_continuous (x y s : ℝ) (hx : 0<x) (hy : 0<y) :
    (∃ z : ℝ, 0<z ∧ detMode (x^2) (y^2) s z<0) ↔ (x+y)^2<s := by
  constructor
  · rintro ⟨z,hz,h⟩
    have hh : 0 < (s-(x+y)^2)*z := by
      unfold detMode at h
      nlinarith [sq_nonneg (x*z-y)]
    exact sub_pos.mp (pos_of_mul_pos_left hh hz.le)
  · intro h
    refine ⟨y/x,by positivity,?_⟩
    rw [solution_discrete _ _ _ _ (by positivity)]
    have hz : x^2+y^2+x^2*(y/x)+y^2/(y/x)=(x+y)^2 := by field_simp; ring
    rwa [hz]

theorem solution_gap (q : ℝ) (hq : 4 ≤ q) :
    0<detMode 1 1 5 q ∧ detMode 1 1 4 1=0 := by
  unfold detMode
  exact ⟨by nlinarith, by norm_num⟩

theorem solution_printed_sign (r z s : ℝ) (hr : 0<r) (hz : 0<z) (hs : 0 ≤ s) :
    -1/z-r-s/z<0 := by
  have ht : 0<1/z := by positivity
  rw [neg_div]
  linarith [div_nonneg hs hz.le]

end
end BioProblems.Proofs.OrganoidPatternSpectrum
