import BioProblems.Statements.NanogAlleleFold
open BioProblems.Statements.NanogAlleleFold

namespace BioProblems.Proofs.NanogAlleleFold

/- PMC5479053 · Eqs. (7)–(14), Fig. 2 A–C · https://pmc.ncbi.nlm.nih.gov/articles/PMC5479053/ -/
theorem solution_reporter (x : ℝ) :
    polyN (1/10) (4*(1331/14400)) x = 0 ↔ x=11/60 ∨ x=11/30 ∨ x=11/20 := by
  have e : polyN (1/10) (4*(1331/14400)) x =
      (x-11/60)*((x-11/30)*(x-11/20)) := by unfold polyN; ring
  rw [e,mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero]

theorem solution_low (x : ℝ) (h : x ≤ 4/5) :
    polyN (1/10) (1331/14400) x < 0 := by
  unfold polyN
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x),sq_nonneg (x-1331/8640)]

theorem solution_high (x y : ℝ) (hx : 4/5 ≤ x) (hy : x < y) :
    polyN (1/10) (1331/14400) x < polyN (1/10) (1331/14400) y := by
  have hp : 0 < y^2+x*y+x^2-11/10*(x+y)+1331/14400 := by
    nlinarith [sq_nonneg (x-4/5),sq_nonneg (y-4/5),
      mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (hx.trans hy.le))]
  unfold polyN
  nlinarith [mul_pos (sub_pos.mpr hy) hp]

theorem solution_wild :
    ∃! x : ℝ, polyN (1/10) (1331/14400) x = 0 := by
  let f := polyN (1/10) (1331/14400)
  have hc : Continuous f := by unfold f polyN; fun_prop
  obtain ⟨x,_,he⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 1) (f 2) by norm_num [Set.mem_Icc,f,polyN])
  refine ⟨x,he,?_⟩
  intro y hy
  have aux (z : ℝ) (hz : f z = 0) : 4/5 ≤ z := by
    by_contra! hh
    exact (solution_low z hh.le).ne hz
  rcases lt_trichotomy y x with h|h|h
  · exact ((solution_high y x (aux y hy) h).ne (hy.trans he.symm)).elim
  · exact h
  · exact ((solution_high x y (aux x he) h).ne (he.trans hy.symm)).elim

theorem solution_misprint :
    discN (1/8) ((27/64)^2) < 0 ∧ discN (1/8) (27/64) = 0 := by
  norm_num [discN]

theorem solution_correct_cusp (n : ℝ) :
    polyN (1/8) (27/64) n = (n-3/8)^3 := by unfold polyN; ring

theorem solution_fold (t : ℝ) :
    polyN (t-2*t^2) (4*t*(1-t)^3) (2*t*(1-t))=0 ∧
    3*(2*t*(1-t))^2-2*(1+(t-2*t^2))*(2*t*(1-t))+4*t*(1-t)^3=0 := by
  unfold polyN
  constructor <;> ring

theorem solution_fold_curve (a g : ℝ) (hg : 0 < g) (ha : a ≤ 1/8) :
    discN a g = 0 ↔
    g=(-a^2+5*a/2+1/8)+Real.sqrt ((1/4-2*a)^3) ∨
    g=(-a^2+5*a/2+1/8)-Real.sqrt ((1/4-2*a)^3) := by
  have ht : 0 ≤ 1/4-2*a := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ (1/4-2*a)^3 by positivity)
  unfold discN
  rw [mul_eq_zero,or_iff_right (by positivity : (4:ℝ)*g ≠ 0),sub_eq_zero]
  conv_lhs => lhs; rw [← hs]
  rw [sq_eq_sq_iff_eq_or_eq_neg]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

end BioProblems.Proofs.NanogAlleleFold
