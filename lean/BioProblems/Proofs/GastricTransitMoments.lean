import BioProblems.Statements.GastricTransitMoments
open BioProblems.Statements.GastricTransitMoments

namespace BioProblems.Proofs.GastricTransitMoments

/- PMC9608908 · Eqs. (1)–(4), Results 3.2, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9608908/ -/
theorem solution_chain (u v w d : ℝ) (h : u+v=d) (j : w=v) : u+w=d := by linarith
theorem solution_exposure (c A B d : ℝ) (hc : 0 < c) (h : A*c=d) (g : B*c=d) :
    A=B := mul_right_cancel₀ hc.ne' (h.trans g.symm)
theorem solution_area_ratio (c d g f : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hg : 0 < g) (hf : 0 < f) : (d/(c*g*f))/(d/c)=1/(g*f) := by field_simp
theorem solution_mean (t v c d a m : ℝ) (hc : 0 < c) (ha : 0 < a)
    (e : c*a=d) (b : c*m=d*t+v*a) : m/a=moment t v c := by
  unfold moment
  field_simp
  rw [mul_comm m c,b,← e]
  ring
theorem solution_order (v c : ℝ) :
    moment (1.9*0.27) v c < moment (1.9*0.45) v c ∧
    moment (1.9*0.45) v c < moment 1.9 v c := by unfold moment; constructor <;> linarith
theorem solution_week (v c : ℝ) : moment 1.9 v c - moment (1.9*0.27) v c=1.387 := by
  unfold moment
  ring
theorem solution_month (v c : ℝ) : moment 1.9 v c - moment (1.9*0.45) v c=1.045 := by
  unfold moment
  ring

end BioProblems.Proofs.GastricTransitMoments
