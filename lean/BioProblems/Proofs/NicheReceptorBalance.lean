import BioProblems.Statements.NicheReceptorBalance
open BioProblems.Statements.NicheReceptorBalance

/- Methods (1a)–(1d), (2a)–(2d), (3a)–(3b), (4a)–(4b).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6057462.1/PMC6057462.1.xml -/
namespace BioProblems.Proofs.NicheReceptorBalance
noncomputable section

theorem solution_unique (g c h T x y : ℝ) (hg : 0 < g) (hc : 0 ≤ c)
    (hh : 0 < h) (ht : 0 ≤ T) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    demand g c h T x = demand g c h T y ↔ x=y := by
  have hp : 0 < g+c*T*h/((h+c*x)*(h+c*y)) := by positivity
  have e : demand g c h T x-demand g c h T y =
      (x-y)*(g+c*T*h/((h+c*x)*(h+c*y))) := by
    unfold demand
    field_simp
    ring
  rw [← sub_eq_zero,e,mul_eq_zero,sub_eq_zero,or_iff_left hp.ne']

theorem solution_order (E F x y p g c h T : ℝ) (hg : 0<g) (hc : 0≤c)
    (hh : 0<h) (ht : 0≤T) (he : 0≤E) (hf : E<F) (hx : 0<x) (hy : 0<y)
    (a : demand g c h T x+E*x=p) (b : demand g c h T y+F*y=p) :
    y < x ∧ E*x < F*y := by
  have hp : 0 < g+c*T*h/((h+c*x)*(h+c*y)) := by positivity
  have e : demand g c h T x-demand g c h T y =
      (x-y)*(g+c*T*h/((h+c*x)*(h+c*y))) := by
    unfold demand
    field_simp
    ring
  have lt : y < x := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hp.le,
      mul_le_mul_of_nonneg_left hn he, mul_lt_mul_of_pos_right hf hy]
  exact ⟨lt,by linarith [mul_pos (sub_pos.mpr lt) hp]⟩

end
end BioProblems.Proofs.NicheReceptorBalance
