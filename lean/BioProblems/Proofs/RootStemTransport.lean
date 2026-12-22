import BioProblems.Statements.RootStemTransport
open BioProblems.Statements.RootStemTransport

namespace BioProblems.Proofs.RootStemTransport

/- PMC7044435, Methods, Boolean and continuous networks, SHR movement equations and Fig. 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7044435/ -/
theorem solution_counter : gate 2 (1/4)>1 ∧ gate 2 1 ≠ 0 := by norm_num [gate]

theorem solution_repaired (u a b : ℝ) (h : a<b) :
    (a-a)/(b-a)=0 ∧ (b-a)/(b-a)=1 ∧
    (0≤(u-a)/(b-a) ∧ (u-a)/(b-a)≤1 ↔ a≤u ∧ u≤b) := by
  have hp := sub_pos.mpr h
  rw [sub_self,zero_div,div_self hp.ne',le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · rfl
  constructor
  · rfl
  simp only [zero_mul,one_mul]
  constructor <;> intro hi <;> constructor <;> linarith

theorem solution_interface (d e x y : ℝ) :
    (x+e*y-d*x)+(y+d*x-e*y)=x+y := by ring

theorem solution_ratio (x y d : ℝ) (h : 0<d) : d*x/2=d*y ↔ x=2*y := by
  constructor
  · intro he
    exact mul_left_cancel₀ h.ne' (by linarith : d*x=d*(2*y))
  · intro he
    rw [he]
    ring

theorem solution_positive_step (x d u : ℝ) (hx : 0≤x) (hd : d≤1/4) (hu : 0≤u) :
    0≤x+u-4*d*x := by nlinarith [mul_le_mul_of_nonneg_right hd hx]

theorem solution_switch (x y k : ℝ) (h : x=2*y) :
    (k<x ∧ ¬k<y) ↔ (y≤k ∧ k<2*y) := by rw [h,not_lt,and_comm]

end BioProblems.Proofs.RootStemTransport
