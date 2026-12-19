import BioProblems.Statements.NonlocalTherapyFeasibility

open BioProblems.Statements.NonlocalTherapyFeasibility

/- CP, C1–C4, ass:coeff through ass:fc0, ass:j2 through ass:initial2, thm:excont, thm:optcond
   https://arxiv.org/src/2304.08867 -/
namespace BioProblems.Proofs.NonlocalTherapyFeasibility
noncomputable section

theorem solution_empty : ¬∃ m e v : ℝ, allowed m e v := by
  rintro ⟨m,e,v,h⟩
  unfold allowed at h
  obtain ⟨a,b,c,d⟩ := h
  nlinarith

theorem solution_exact (lo hi M : ℝ) (hl : 0 ≤ lo) (hh : lo ≤ hi) (hm : 0 ≤ M) :
    (∃ m e v : ℝ, lo ≤ m ∧ m ≤ hi ∧ m^2 ≤ e ∧ 0 ≤ v ∧ e+v ≤ M^2) ↔ lo ≤ M := by
  constructor
  · rintro ⟨m,e,v,h,_,he,hv,hb⟩
    nlinarith
  · intro h
    exact ⟨lo,lo^2,0,le_rfl,hh,le_rfl,le_rfl,by nlinarith⟩

theorem solution_control_variation (a b h p r u v x y : ℝ) :
    -h*p*(x-u)+r*(y-v)+a*u*(x-u)+b*v*(y-v) =
     (-h*p+a*u)*(x-u)+(r+b*v)*(y-v) := by ring

theorem solution_endpoints : (1:ℝ)^2+0  ≤  1^2 ∧ ¬ (1:ℝ)^2+0  ≤  (1/2)^2 := by norm_num

end
end BioProblems.Proofs.NonlocalTherapyFeasibility
