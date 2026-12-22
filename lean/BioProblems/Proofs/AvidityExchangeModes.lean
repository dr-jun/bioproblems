import BioProblems.Statements.AvidityExchangeModes

noncomputable section
namespace BioProblems.Proofs.AvidityExchangeModes
open BioProblems.Statements.AvidityExchangeModes

theorem solution_between {a b r s : ℝ} (ha : 0<a) (hb : 0<b) (hrs : r<s) :
    r < hazard a b r s ∧ hazard a b r s < s := by
  rw [hazard,lt_div_iff₀ (add_pos ha hb),div_lt_iff₀ (add_pos ha hb)]
  constructor <;> nlinarith

theorem solution_decay (a b r s : ℝ) :
    (a+b)*(a*r^2+b*s^2)-(a*r+b*s)^2=a*b*(r-s)^2 := by ring

theorem solution_distinct {a b r s : ℝ} (ha : 0<a) (hb : 0<b) :
    (a+b)*(a*r^2+b*s^2)=(a*r+b*s)^2 ↔ r=s := by
  rw [← sub_eq_zero, solution_decay]
  simp [ha.ne',hb.ne',sub_eq_zero]

theorem solution_recovery {a b r s : ℝ} (h : r≠s) :
    ((a*r+b*s)-s*(a+b))/(r-s)=a := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  ring

theorem solution_affinity : (99:ℝ)<7020*463/(258*127) ∧ (7020:ℝ)*463/(258*127)<100 := by norm_num

end BioProblems.Proofs.AvidityExchangeModes
