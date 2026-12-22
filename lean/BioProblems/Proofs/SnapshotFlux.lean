import BioProblems.Statements.SnapshotFlux

namespace BioProblems.Proofs.SnapshotFlux
open BioProblems.Statements.SnapshotFlux

theorem solution_indistinguishable (c d w x y : ℝ) : resid c d w x y = 0 := by
  unfold resid vx vy growth
  ring

theorem solution_arbitrary_rotation (c d w z : ℝ) (h : w ≠ z) :
    (∀ x y, resid c d w x y = resid c d z x y) ∧ vy c d w 1 0 ≠ vy c d z 1 0 := by
  exact ⟨fun x y => by rw [solution_indistinguishable,solution_indistinguishable],by simpa [vy]⟩

theorem solution_flux (p v j g d h t : ℝ)
    (he : t + v = g*p + d*h) (hj : j = v-d*h) : t+j = g*p := by linarith

theorem solution_pathwise_log (g D p r : ℝ) (hp : p ≠ 0) (h : r=(g-D)*p) :
    r/p = g-D := by rw [h,mul_div_cancel_right₀ _ hp]

theorem solution_euler_bias (d h v : ℝ) (hh : 0 < h) (hv : v ≠ 0) :
    d < ((v*h)^2+2*d*h)/(2*h) ∧ (((v*h)^2+2*d*h)/(2*h)-v^2*h/2 = d) := by
  constructor
  · rw [lt_div_iff₀ (by positivity : 0 < 2*h)]
    nlinarith [sq_pos_of_ne_zero (mul_ne_zero hv hh.ne')]
  · field_simp; ring

theorem solution_action (d s v : ℝ) :
    (v+d*s)^2 = v^2+2*d*s*v+d^2*s^2 := by ring

theorem solution_count (N : ℕ) (hn : 0 < N) :
    1 < ((N:ℝ)+1)/N ∧ (N:ℝ)/N=1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  exact ⟨(lt_div_iff₀ hp).mpr (by linarith), div_self hp.ne'⟩

theorem solution_density_transport_gap :
    (0:ℝ) ≠ -(2:ℝ) ∧ (0:ℝ)-(-2:ℝ)=2 := by norm_num

theorem solution_gaussian_penalty (x y d w c : ℝ) :
    vx c d w x y ^ 2 + vy c d w x y ^ 2 =
    ((c-d)^2+w^2)*(x^2+y^2) := by
  unfold vx vy
  ring

end BioProblems.Proofs.SnapshotFlux
