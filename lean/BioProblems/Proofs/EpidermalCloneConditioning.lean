import BioProblems.Statements.EpidermalCloneConditioning

open BioProblems.Statements.EpidermalCloneConditioning

/- Equations 1–5, clonal and fate analyses, Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12475150.1/PMC12475150.1.xml -/
namespace BioProblems.Proofs.EpidermalCloneConditioning
noncomputable section

theorem solution_factorization (b d E : ℝ) (h : b ≠ d) (he : b*E ≠ d) :
    meanAlive b d E * survive b d E = E := by
  unfold meanAlive survive
  field_simp [sub_ne_zero.mpr h,sub_ne_zero.mpr he]

theorem solution_fates (r x : ℝ) (hr : r ∈ Set.Icc (0:ℝ) (1/2))
    (hx : x ∈ Set.Icc (-1:ℝ) 1) :
    0 ≤ r*(1+x) ∧ 0 ≤ 1-2*r ∧ 0 ≤ r*(1-x) ∧
      r*(1+x)+(1-2*r)+r*(1-x)=1 ∧ r*(1+x)-r*(1-x)=2*r*x := by
  refine ⟨mul_nonneg hr.1 (by linarith [hx.1]),by linarith [hr.2],
    mul_nonneg hr.1 (by linarith [hx.2]),by ring,by ring⟩

theorem solution_equation_five (r x l E : ℝ) (hr : 0<r) (hl : 0<l) (hx : x≠0) :
    meanAlive (l*r*(1+x)) (l*r*(1-x)) E = ((1+x)*E-(1-x))/(2*x) := by
  unfold meanAlive
  rw [show l*r*(1+x)-l*r*(1-x)=2*l*r*x by ring]
  field_simp

theorem solution_neutral (b t : ℝ) (hb : 0≤b) (ht : 0≤t) :
    (1+b*t)*(1/(1+b*t))=1 ∧ (1:ℝ) ≠ ((1+0)*1-(1-0))/(2*0) := by
  constructor
  · field_simp
  · norm_num

theorem solution_time (b d E n : ℝ) (h : b≠d) (hb : 0<b) :
    meanAlive b d E = n ↔ E = (d+(b-d)*n)/b := by
  unfold meanAlive
  rw [div_eq_iff (sub_ne_zero.mpr h),eq_div_iff hb.ne']
  constructor <;> intro ha <;> linarith

end
end BioProblems.Proofs.EpidermalCloneConditioning
