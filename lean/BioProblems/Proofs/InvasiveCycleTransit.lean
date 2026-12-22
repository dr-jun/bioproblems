import BioProblems.Statements.InvasiveCycleTransit

noncomputable section
namespace BioProblems.Proofs.InvasiveCycleTransit
open BioProblems.Statements.InvasiveCycleTransit

theorem solution_refractory (b m p : ℝ) (hb : 0 < b) (hm : 0 < m) :
    (∃ h : ℝ, 0 < h ∧ matched b m p h) ↔ m/(b+m) < p := by
  rw [div_lt_iff₀ (by positivity)]
  constructor
  · rintro ⟨h,hh,he⟩
    unfold matched at he
    have g : 0 < h*((b+m)*p-m) := he.symm ▸ mul_pos hb hm
    linarith [pos_of_mul_pos_right g hh.le]
  · intro h
    have d : 0 < (b+m)*p-m := by linarith
    exact ⟨b*m/((b+m)*p-m), div_pos (mul_pos hb hm) d, div_mul_cancel₀ _ d.ne'⟩

theorem solution_tail (b m h p : ℝ) (hb : 0 < b) (hh : 0 < h) :
    (h*p/(b+h) = m*((1-p)/b+p/(b+h))) ↔ matched b m p h := by
  unfold matched
  field_simp
  constructor <;> intro g <;> linarith

theorem solution_transport (p w r : ℝ) :
    p*(w-r*p+r)+(1-p)*(w-r*p)=w := by ring

theorem solution_printed_source_fails :
    (1:ℝ)/5+3/10+1/10+1/5+1/5=1 ∧
      (2:ℝ)*(3/10)-2*(1/10)=2/5 ∧ (2:ℝ)*(3/10) ≠ 2*(1/10) := by norm_num

theorem solution_repaired_cycle (m u v w h : ℝ) :
    (2*m-u)+(u-v)+(v-w)+(w-h)+(h-m)=m := by ring

theorem solution_repaired_source_unique (g s x : ℝ) (hg : 0 < g) :
    -g*s+g*x=0 ↔ x=s := by
  have e : -g*s+g*x=g*(x-s) := by ring
  rw [e,mul_eq_zero,or_iff_right hg.ne',sub_eq_zero]

theorem solution_directed_change (p r : ℝ) (hp : 0 < p) (hu : p < 1) (hr : r < 0) :
    p*(1-p)*r < 0 := mul_neg_of_pos_of_neg (mul_pos hp (sub_pos.mpr hu)) hr

end BioProblems.Proofs.InvasiveCycleTransit
