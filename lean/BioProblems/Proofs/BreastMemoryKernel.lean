import BioProblems.Statements.BreastMemoryKernel
open BioProblems.Statements.BreastMemoryKernel

namespace BioProblems.Proofs.BreastMemoryKernel

/- PMC13394874, Eqs. 1–4, generalized Langevin equation and effective friction · https://doi.org/10.1016/j.bpj.2026.06.017 -/
theorem solution_constant (g v t : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    g*v*t=g*v ↔ t=1 := by
  constructor
  · intro he
    exact mul_left_cancel₀ (mul_ne_zero hg hv) (show g*v*t=g*v*1 by rw [mul_one,he])
  · rintro rfl
    ring
theorem solution_counter : (1:ℝ)*1*2≠1*1 := by norm_num
theorem solution_local (g a b u v x : ℝ) :
    g*x+a*(u*x)+b*(v*x)=effective g a b u v*x := by unfold effective; ring
theorem solution_gradient_counter : (0:ℝ)<1 ∧ ¬ (1:ℝ)<0 := by norm_num
theorem solution_pore (s t : ℝ) (g : ℝ → ℝ) (hs : s < t)
    (mono : StrictAnti g) : g t < g s ∧ ¬g s < g t := by
  exact ⟨mono hs,not_lt_of_ge (mono hs).le⟩
theorem solution_gradient (a u v b G : ℝ) (hb : 0 < b) (hg : 0 < G) :
    (a*u+b*v)/G < a*u/G ↔ v < 0 := by
  rw [div_lt_div_iff_of_pos_right hg]
  have hu : b*v < b*0 ↔ v < 0 := mul_lt_mul_iff_right₀ hb
  rw [← hu,mul_zero]
  constructor <;> intro h <;> linarith
theorem solution_bound (g a b u v x y z A B : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |y-u*x| ≤ A) (k : |z-v*x| ≤ B) :
    |g*x+a*y+b*z-effective g a b u v*x| ≤ a*A+b*B := by
  have hh : g*x+a*y+b*z-effective g a b u v*x=a*(y-u*x)+b*(z-v*x) := by
    unfold effective
    ring
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left k hb)

end BioProblems.Proofs.BreastMemoryKernel
