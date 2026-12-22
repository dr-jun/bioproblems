import BioProblems.Statements.CherenkovTissueFit
open BioProblems.Statements.CherenkovTissueFit

namespace BioProblems.Proofs.CherenkovTissueFit

/- PMC13246582 · Eqs. (2)–(4), Figs. 3, 5, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13246582/ -/
theorem solution_uniform_peak_false :
    light 0.1 30 < light 0.1 40 ∧ light 0.01 30 > light 0.01 40 := by
  norm_num [light,n,d]

theorem solution_no_pole (a b : ℝ) (ha : 0 ≤ a) (hb : 2 ≤ b) :
    0 < d a b := by
  have h : 0 ≤ b-2 := by linarith
  have hb' : 0 < b := by linarith
  have e : d a b = 0.014 + 0.31*a + 0.01*b + 0.1299*a^2 + 0.392*a*b +
      0.000313*b^2 + 3.7495*a^3 + 1.5731*a^2*(b-2) := by unfold d; ring
  rw [e]
  positivity

theorem solution_scatter (a x y A B C D E F : ℝ)
    (h1 : 0 < d a x) (h2 : 0 < d a y) (h : x < y)
    (hx : n a x = A*x^2+B*x+C) (hy : n a y = A*y^2+B*y+C)
    (dx : d a x = D*x^2+E*x+F) (dy : d a y = D*y^2+E*y+F) :
    light a x < light a y ↔ 0 < (A*E-B*D)*x*y + (A*F-C*D)*(x+y) + B*F-C*E := by
  unfold light
  rw [div_lt_div_iff₀ h1 h2,hx,hy,dx,dy,← sub_pos]
  have eq : (A*y^2+B*y+C)*(D*x^2+E*x+F) - (A*x^2+B*x+C)*(D*y^2+E*y+F) =
      (y-x)*((A*E-B*D)*x*y + (A*F-C*D)*(x+y) + B*F-C*E) := by ring
  rw [eq, mul_pos_iff_of_pos_left (sub_pos.mpr h)]

end BioProblems.Proofs.CherenkovTissueFit
