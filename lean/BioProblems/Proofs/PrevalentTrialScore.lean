import BioProblems.Statements.PrevalentTrialScore

namespace BioProblems.Proofs.PrevalentTrialScore

/- PMC5646711 · §§2–3, Eqs. (1)–(7), Theorems 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5646711/ -/
open BioProblems.Statements.PrevalentTrialScore

theorem solution_shift (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) : selected a b x y = a/(a+b) ↔ x=y := by
  unfold selected
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have : a*b*(x-y)=0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  · intro h; rw [h]; ring

theorem solution_weight (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    (selected a b x y / x)/(selected b a y x / y) = a/b := by
  unfold selected
  rw [add_comm (b*y)]
  field_simp

theorem solution_risk (a b x y : ℝ) (h : 0 < a+b) :
    a*(x-(a*x+b*y)/(a+b))+b*(y-(a*x+b*y)/(a+b))=0 := by
  field_simp
  ring

theorem solution_balance_counter :
    ((1:ℝ)+3)/2=2 ∧ (((1:ℝ)-2)^2+(3-2)^2)/2 ≠ (2-2)^2 := by norm_num

theorem solution_index_counter :
    ((0:ℝ)-1/2)/2+(1-1/2)/2=0 ∧ ((0:ℝ)-1/2)/2+(0-1/2)/2 ≠ 0 := by norm_num

theorem solution_corrected_pair (a b p t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*((t-p)/a)+b*((1-t-p)/b)=1-2*p := by field_simp; ring

end BioProblems.Proofs.PrevalentTrialScore
