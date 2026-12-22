import BioProblems.Statements.PseudotimeCoefficientStability

noncomputable section
namespace BioProblems.Proofs.PseudotimeCoefficientStability
open BioProblems.Statements.PseudotimeCoefficientStability

theorem solution_warp_order (e a b : ℝ) (he : 0<e) (h : e<1)
    (hb : b≤1) (hab : a<b) : warp e a < warp e b := by
  have h₁ : 0 < 1+e*(1-a-b) := by nlinarith
  unfold warp
  linarith [mul_pos (sub_pos.mpr hab) h₁]
theorem solution_distance (e r : ℝ) :
    (warp e r-r)^2 = e^2*(r^2-2*r^3+r^4) := by unfold warp; ring
theorem solution_small (δ : ℝ) (h : 0<δ) :
    ∃ e : ℝ, 0<e ∧ e<1 ∧ 0<e^2/30 ∧ e^2/30<δ^2 := by
  let e := min δ (1/2)
  have he : 0 < e := lt_min h (by norm_num)
  have he' : e ≤ δ := min_le_left _ _
  have he'' : e ≤ 1/2 := min_le_right _ _
  exact ⟨e, he, by linarith, by positivity, by nlinarith [sq_pos_of_pos he]⟩
theorem solution_common_path (x s : ℝ) :
    HasDerivAt (fun _ : ℝ => x) (fieldRow x 1 1 2) s ∧
    HasDerivAt (fun _ : ℝ => x) (fieldRow x (3/2) (1/2) 2) s := by
  have h : fieldRow x 1 1 2 = 0 := by unfold fieldRow; ring
  have g : fieldRow x (3/2) (1/2) 2 = 0 := by unfold fieldRow; ring
  rw [h,g]
  exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
theorem solution_fixed_gap : ((3/2:ℝ)-1)^2 + (1/2-1)^2 = 1/2 := by norm_num
theorem solution_null (t : ℝ) : t*((3/2:ℝ)-1)+t*(1/2-1)=0 := by ring
theorem solution_equations (s : ℝ) (a : ℝ) :
    HasDerivAt (fun _ : ℝ => 1/2)
      ((1/2)*((1+a)*1+(1-a)*1+1*1-3)) s ∧
    HasDerivAt (fun _ : ℝ => 1)
      (1*((1+a)*1+(1-a)*1-2)) s := by
  rw [show (1/2:ℝ)*((1+a)*1+(1-a)*1+1*1-3) = 0 by ring,
    show (1:ℝ)*((1+a)*1+(1-a)*1-2) = 0 by ring]
  exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
theorem solution_not_continuous :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < 1 →
      e^2/30 < δ^2 → ((3/2:ℝ)-1)^2+(1/2-1)^2 < ε := by
  intro hc
  obtain ⟨δ, hd, h⟩ := hc (1/2) (by norm_num)
  obtain ⟨e, he, he', _, hs⟩ := solution_small δ hd
  exact (not_lt_of_ge solution_fixed_gap.ge) (h e he he' hs)
theorem solution_regularized (r a : ℝ) (hr : 0<r) (ha : a ≠ 0) :
    0 < r*(a^2+(-a)^2) := by positivity
theorem solution_corrected (m L e z : ℝ) (hm : 0 < m) (h : m*z^2 ≤ L^2*e^2) :
    z^2 ≤ L^2*e^2/m := (le_div_iff₀ hm).mpr (by linarith)

end BioProblems.Proofs.PseudotimeCoefficientStability
