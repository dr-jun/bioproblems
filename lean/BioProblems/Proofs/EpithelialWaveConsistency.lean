import BioProblems.Statements.EpithelialWaveConsistency
open BioProblems.Statements.EpithelialWaveConsistency

namespace BioProblems.Proofs.EpithelialWaveConsistency

/- PMC7892579 · Eqs. (1)–(11), (19)–(41), (43)–(67), Figs. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7892579/ -/
theorem solution_spacing (l x r : ℝ) :
    (x+r)/2-(l+x)/2 = ((r-x)+(x-l))/2 ∧ (x+r)/2-(x+r)/2=0 := by
  constructor <;> ring
theorem solution_spacing_error : ((3:ℝ)-1)+(3-1) ≠ (3-1)+(1-0) := by norm_num
theorem solution_momentum (r v rt rx vt vx : ℝ) :
    rt*v+r*vt+rx*v^2+2*r*v*vx = v*(rt+rx*v+r*vx)+r*(vt+v*vx) := by ring
theorem solution_pair (p u v m q : ℝ) (f : m*u=p) (g : q*v= -p) :
    m*q*(u+v)=p*(q-m) := by linear_combination q*f + m*g
theorem solution_direction (p u v m q : ℝ) (f : m*u=p) (g : q*v= -p)
    (a : 0 < p) (b : 0 < m) (c : m<q) : 0<u+v := by
  have e : 0 < m*q*(u+v) := by rw [solution_pair p u v m q f g]; exact mul_pos a (sub_pos.mpr c)
  exact pos_of_mul_pos_right e (mul_pos b (lt_trans b c)).le
theorem solution_flux (x t h dt : ℝ) (ph : 0<h) (pt : 0<dt) :
    x-t-dt*((x+h-t)-(x-t))/h=x-(t+dt) ∧ x-t+dt*((x+h-t)-(x-t))/h ≠ x-(t+dt) := by
  have hj : dt*((x+h-t)-(x-t))/h=dt := by field_simp; ring
  rw [hj]
  constructor <;> linarith
theorem solution_average (h a : ℝ) (ph : 0<h) : h*a/h=a ∧ (2:ℝ)*1≠1 := by
  constructor
  · field_simp
  · norm_num
theorem solution_printed : (13:ℝ)/12*(1-2+3)^2+1/4*(1-4+3) = 13/3 ∧
    (13:ℝ)/12*(-1-0+1)^2+1/4*(-1-1)<0 := by norm_num
theorem solution_indicator (a b c d : ℝ) : 0≤beta a b c d := by unfold beta; positivity
theorem solution_ramp (x h : ℝ) :
    beta (x-2*h) (x-h) x (x-2*h-4*(x-h)+3*x)=h^2 ∧
    beta (x-h) x (x+h) (x-h-(x+h))=h^2 ∧
    beta x (x+h) (x+2*h) (3*x-4*(x+h)+(x+2*h))=h^2 := by
  unfold beta
  constructor
  · ring
  · constructor <;> ring

end BioProblems.Proofs.EpithelialWaveConsistency
