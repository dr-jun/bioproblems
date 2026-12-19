import BioProblems.Statements.PersisterLineageTiming

open BioProblems.Statements.PersisterLineageTiming

/- Euler–Lotka Eq. (1), M0–M3, barcode Eqs. (2) and (3), lineage experiments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12469175.1/PMC12469175.1.xml -/
namespace BioProblems.Proofs.PersisterLineageTiming
noncomputable section

theorem solution_renewal (v b c : ℝ) (h : 2*b<1) :
    v=c+2*b*v ↔ v=c/(1-2*b) := by
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro g <;> linarith

theorem solution_line (v b c : ℝ) (h : b<1) :
    v=c+b*v ↔ v=c/(1-b) := by
  rw [eq_div_iff (sub_pos.mpr h).ne']
  constructor <;> intro g <;> linarith

theorem solution_exact :
    (0.0375:ℝ)/(1-2*0.05)=1/24 ∧ (0.55:ℝ)/(1-2*0.1)=11/16 ∧
    (0.0375:ℝ)/(1-0.05)=3/76 ∧ (0.55:ℝ)/(1-0.1)=11/18 := by norm_num

theorem solution_dependence (p a b : ℝ) :
    mass p (a^2) (b^2)-(mass p a b)^2=p*(1-p)*(a-b)^2 := by unfold mass; ring

theorem solution_distinguish (p a b : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) (h : a≠b) :
    (mass p a b)^2 < mass p (a^2) (b^2) := by
  rw [← sub_pos,solution_dependence]
  exact mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

theorem solution_ambiguity (p : ℝ) :
    entropyTwo p=entropyTwo (1-p) := by
  unfold entropyTwo
  rw [sub_sub_cancel]
  ring

theorem solution_lotka (b d g : ℝ) (h : 0<b+d+g) :
    2*b/(b+d+g)=1 ↔ g=b-d := by
  rw [div_eq_iff h.ne']
  constructor <;> intro k <;> linarith

end
end BioProblems.Proofs.PersisterLineageTiming
