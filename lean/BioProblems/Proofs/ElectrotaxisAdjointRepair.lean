import BioProblems.Statements.ElectrotaxisAdjointRepair
open BioProblems.Statements.ElectrotaxisAdjointRepair

namespace BioProblems.Proofs.ElectrotaxisAdjointRepair

/- PMC11186957 · Eqs. (1)–(9), (14)–(45), speed and distance control · https://pmc.ncbi.nlm.nih.gov/articles/PMC11186957/ -/
theorem solution_rectifier (e : ℝ) : signal e = e ↔ 0 ≤ e := max_eq_left_iff
theorem solution_distance (g E : ℝ) (h : 0 < g) :
    -E+g*((E-1)/g)-1 = -2 ∧ E+g*((1-E)/g)=1 := by
  constructor <;> field_simp <;> ring
theorem solution_terminal (a g E : ℝ) :
    -a*E+g*((E-1)+1)=(g-a)*E ∧ -g*E+g*((E-1)+1)=0 ∧
    (-(1:ℝ)*1+2*((1:ℝ)-1+1)) ≠ 0 := by
  refine ⟨by ring,by ring,by norm_num⟩
theorem solution_forcing (a L b Y : ℝ) (h : a > 0) :
    a*L-b*Y ≠ a*(1+L)-b*Y ∧ (a*(1+L)-b*Y)+b*Y=a*(1+L) := by
  exact ⟨by linarith,by ring⟩
theorem solution_kernel (a g b E B : ℝ) (h : b ≠ g) :
    a*(-g*E+b*B)/(b-g) + b*(a*(E-B)/(b-g)) = a*E := by
  have hz := sub_ne_zero.mpr h
  field_simp
  ring
theorem solution_plateau (a g v e I s c : ℝ) (ha : 0 < a) (hv : 0 < v) (hg : 0 < g)
    (h : -g*v + a*signal e = 0) (hs : s-e-I=0) :
    e = g*v/a ∧ c*(s-I)=c*(g*v/a) := by
  have he : 0 < e := by
    by_contra! hle
    rw [signal,max_eq_right hle,mul_zero,add_zero] at h
    nlinarith [mul_pos hg hv]
  rw [signal,max_eq_left he.le] at h
  have eq : e = g*v/a := (eq_div_iff ha.ne').2 (by nlinarith)
  exact ⟨eq,by rw [← eq,show s-I=e by linarith]⟩
theorem solution_clipping : (1:ℝ)^2+1^2 > (1/2:ℝ)^2+(1/2:ℝ)^2 := by norm_num

end BioProblems.Proofs.ElectrotaxisAdjointRepair
