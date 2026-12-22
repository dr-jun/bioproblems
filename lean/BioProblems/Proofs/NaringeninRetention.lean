import BioProblems.Statements.NaringeninRetention
open BioProblems.Statements.NaringeninRetention

namespace BioProblems.Proofs.NaringeninRetention

/- PMC9640469 · Eqs. (1)–(3), precipitation inhibition, permeability and in vivo exposure · https://pmc.ncbi.nlm.nih.gov/articles/PMC9640469/ -/
theorem solution_spacing (c a b h : ℝ) :
    concentration c a b h - concentration c a b (2*h) =
      (c-concentration c a b h)*Real.exp (-b*h) := by
  unfold concentration
  rw [show -b*(2*h)= -b*h + -b*h by ring,Real.exp_add]
  ring

theorem solution_drop (c a b h : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    0 < c-concentration c a b h := by
  have e := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hh)
  unfold concentration
  linarith [mul_pos ha (sub_pos.mpr e)]

theorem solution_identify (c a b x y h : ℝ) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h)
    (first : concentration c a b h = concentration c x y h)
    (second : concentration c a b (2*h) = concentration c x y (2*h)) :
    b=y ∧ a=x := by
  have e := solution_spacing c x y h
  rw [← first,← second,solution_spacing] at e
  have d := solution_drop c a b h ha hb hh
  have he := Real.exp_injective (mul_left_cancel₀ d.ne' e)
  have hby := neg_injective (mul_right_cancel₀ hh.ne' he)
  subst y
  have hs := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) hh)
  unfold concentration at first
  exact ⟨rfl,mul_right_cancel₀ (sub_pos.mpr hs).ne' (by linarith)⟩

theorem solution_order (c a b d t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    concentration c a d t < concentration c a b t ↔ b < d := by
  unfold concentration
  rw [sub_lt_sub_iff_left,mul_lt_mul_iff_right₀ ha,sub_lt_sub_iff_left,
    Real.exp_lt_exp,mul_lt_mul_iff_left₀ ht,neg_lt_neg_iff]

theorem solution_degenerate (c b t : ℝ) :
    concentration c 0 b t = c ∧ concentration c b 0 t = c := by simp [concentration]

theorem solution_flux (s c a p : ℝ) (hc : 0 < c) (ha : 0 < a) :
    s*(1/(c*a))=p ↔ s=p*c*a := by
  rw [← mul_div_assoc,mul_one,div_eq_iff (by positivity),mul_assoc]

end BioProblems.Proofs.NaringeninRetention
