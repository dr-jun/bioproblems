import BioProblems.Statements.JunctionRelaxationLimit
open BioProblems.Statements.JunctionRelaxationLimit

namespace BioProblems.Proofs.JunctionRelaxationLimit

/- PMC11500814 · Eqs. (1)–(5), Figs. 1–4, Implementation of T1 transitions · https://pmc.ncbi.nlm.nih.gov/articles/PMC11500814/ -/
theorem solution_threshold (a b l k : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    (a+b+l)*(a*b+a*l+b*l-2*k)>a*b*l ↔ k < boundary a b l := by
  unfold boundary
  rw [lt_div_iff₀ (by positivity : 0 < 2*(a+b+l))]
  constructor <;> intro h <;> linarith

theorem solution_critical (a b l x : ℝ) (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) :
    cubic a b l (boundary a b l) x =
    (x+a+b+l)*(x^2+a*b*l/(a+b+l)) := by
  unfold cubic boundary
  field_simp
  ring

theorem solution_relaxation (a b l m : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (hm : l < m) :
    boundary a b l < boundary a b m := by
  have hm' : 0 < m := by linarith
  have hf : 0 < (a+b+l)*(a+b+m)-a*b := by
    nlinarith [mul_pos ha hb, mul_pos ha hl, mul_pos hb hl, mul_pos ha hm',
      mul_pos hb hm',mul_pos hl hm']
  have hp := mul_pos (mul_pos (add_pos ha hb) (sub_pos.mpr hm)) hf
  unfold boundary
  rw [div_lt_div_iff₀ (by positivity : 0 < 2*(a+b+l)) (by positivity : 0 < 2*(a+b+m))]
  linarith

theorem solution_transfer (n T : ℝ) (h : 0 < n) : (n+1)*(T/(n+1))=T := by
  field_simp

end BioProblems.Proofs.JunctionRelaxationLimit
