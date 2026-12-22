import BioProblems.Statements.InhibitorReciprocalFamily
open BioProblems.Statements.InhibitorReciprocalFamily

namespace BioProblems.Proofs.InhibitorReciprocalFamily

/- PMC10288352 · Eqs. (1)–(3), Fig. 2a–b and inhibition analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC10288352/ -/
theorem solution_pencil (m v k h i x : ℝ) (hm : 0 < m) (hv : 0 < v)
    (hk : 0 < k) (hh : 0 < h) :
    line m v k h i x - (1-k/h)/v = (k+i)*(h*m*x+k)/(v*k*h) ∧
    line m v k h i (-k/(h*m)) = (1-k/h)/v := by
  unfold line
  constructor <;> field_simp <;> ring

theorem solution_quadrant (m v k h : ℝ) (hm : 0 < m) (hv : 0 < v)
    (hk : 0 < k) (hh : k < h) : -k/(h*m) < 0 ∧ 0 < (1-k/h)/v := by
  have h' := hk.trans hh
  exact ⟨div_neg_of_neg_of_pos (by linarith) (by positivity),
    div_pos (sub_pos.mpr ((div_lt_one h').mpr hh)) hv⟩

theorem solution_half (m z k h : ℝ) (hm : 0 < m) (hz : 0 < z) (hk : 0 < k)
    (hh : k < h) : k < (m+z)/(m/k+z/h) ∧ (m+z)/(m/k+z/h) < h := by
  have h' := hk.trans hh
  have e : 0 < m/k+z/h := by positivity
  rw [lt_div_iff₀ e, div_lt_iff₀ e]
  constructor <;> field_simp <;> nlinarith

theorem solution_identification (m v x a b c d : ℝ) (h : a+b = c+d) :
    (m*x*(1+a+b)+1)/v = (m*x*(1+c+d)+1)/v := by
  rw [add_assoc 1 a b, add_assoc 1 c d, h]

theorem solution_nonidentifiability (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (h : t < 1) :
    0 < t*a ∧ 0 < (1-t)*a ∧ 0 < t*b ∧ 0 < (1-t)*b ∧
    t*a+(1-t)*a = a ∧ t*b+(1-t)*b = b := by
  have := sub_pos.mpr h
  exact ⟨by positivity, by positivity, by positivity, by positivity, by ring, by ring⟩

end BioProblems.Proofs.InhibitorReciprocalFamily
