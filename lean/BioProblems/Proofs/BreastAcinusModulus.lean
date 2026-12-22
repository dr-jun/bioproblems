import BioProblems.Statements.BreastAcinusModulus

noncomputable section
namespace BioProblems.Proofs.BreastAcinusModulus
open BioProblems.Statements.BreastAcinusModulus

theorem solution_inverse {j r w : ℝ} (hw : 0<w) (hd : 0<j^2*w^2+r^2) :
    j*storage j r w+(r/w)*loss j r w=1 ∧ j*loss j r w-(r/w)*storage j r w=0 := by
  unfold storage loss
  constructor <;> field_simp
  all_goals ring
theorem solution_peak {j r w : ℝ} (hj : 0<j) (hr : 0<r) (hw : 0<w) :
    loss j r w ≤ 1/(2*j) ∧ (loss j r w=1/(2*j) ↔ j*w=r) := by
  unfold loss
  have h : 0<j^2*w^2+r^2 := by positivity
  constructor
  · rw [div_le_div_iff₀ h (by positivity)]
    nlinarith [sq_nonneg (j*w-r)]
  rw [div_eq_div_iff h.ne' (by positivity)]
  constructor
  · intro e
    have z : (j*w-r)^2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  · intro e
    rw [← e]
    ring
theorem solution_scale (j r w : ℝ) :
    storage (1000*j) (1000*r) w=storage j r w/1000 ∧
    loss (1000*j) (1000*r) w=loss j r w/1000 := by
  unfold storage loss
  rw [show (1000*j)^2*w^2+(1000*r)^2=1000000*(j^2*w^2+r^2) by ring]
  by_cases h : j^2*w^2+r^2=0
  · simp [h]
  constructor <;> field_simp <;> ring
theorem solution_units : (6:ℝ)*1000 > 20 ∧ (6:ℝ) < 20 ∧ (6:ℝ)*1000 ≠ 6 := by norm_num
theorem solution_bead (k a j : ℝ) :
    k*(1000*j)/(1000*a)=k*j/a := by
  rw [mul_left_comm, mul_div_mul_left _ _ (by norm_num : (1000:ℝ)≠0)]
theorem solution_unseen_plateau {j r T : ℝ} (hj : 0<j) (hr : 0<r) (ht : 0<T) :
    let sat := fun (a t : ℝ) => j+r*min t a
    (∀ t : ℝ, t≤T → sat T t=sat (2*T) t) ∧
    (∀ t : ℝ, 2*T≤t → 1/sat (2*T) t < 1/sat T t) := by
  dsimp
  constructor
  · intro t h
    rw [min_eq_left h,min_eq_left (show t≤2*T by linarith)]
  · intro t h
    rw [min_eq_right (show T≤t by linarith),min_eq_right h]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

end BioProblems.Proofs.BreastAcinusModulus
