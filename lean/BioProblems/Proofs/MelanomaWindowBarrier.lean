import BioProblems.Statements.MelanomaWindowBarrier

noncomputable section
namespace BioProblems.Proofs.MelanomaWindowBarrier
open BioProblems.Statements.MelanomaWindowBarrier

theorem solution_window (c h d : ℝ) (hc : 1<c) :
    window c h d ↔ 0<d ∧ 1-d<h ∧ 1<c*(1-d) := by
  have hc' : 0<c := by linarith
  have hz : (1:ℝ)/c < 1-d ↔ 1 < c*(1-d) := by
    rw [div_lt_iff₀ hc', mul_comm (1-d)]
  rw [← hz,window]
  constructor <;> rintro ⟨a,b,f⟩ <;> exact ⟨a,by linarith,by linarith⟩

theorem solution_exists (c h M : ℝ) :
    (∃ d, window c h d ∧ d ≤ M) ↔ max 0 (1-h) < min M (1-1/c) := by
  simp only [window,max_lt_iff,lt_min_iff]
  constructor
  · rintro ⟨d,⟨a,b,f⟩,g⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨f,g⟩⟩
    let v := min M (1-1/c)
    have hp : 0<v := lt_min a f
    have hq : 1-h<v := lt_min b g
    have hl : max 0 (1-h)<v := max_lt hp hq
    obtain ⟨d, hd, hv⟩ := exists_between hl
    exact ⟨d,⟨lt_of_le_of_lt (le_max_left _ _) hd,lt_of_le_of_lt (le_max_right _ _) hd,
      lt_of_lt_of_le hv (min_le_right _ _)⟩,le_trans hv.le (min_le_left _ _)⟩

theorem solution_saddle (c d : ℝ) (hc : 1<c) (hd : 0<d) (hb : d<1-1/c) :
    let q := d/(c-1)
    0 < q ∧ q < 1-d ∧ fx d q (1-d-q) = 0 ∧ fy c q (1-d-q) = 0 ∧
      (1-c)*q*(1-d-q)<0 := by
  have hc' : 0<c := by linarith
  have hm : 0<c-1 := by linarith
  have hf := (div_lt_iff₀ hc').mp (show 1/c < 1-d by linarith)
  have hq : d/(c-1)<1-d := (div_lt_iff₀ hm).mpr (by linarith)
  have hp : 0<d/(c-1) := by positivity
  refine ⟨hp,hq,?_,?_,?_⟩
  · unfold fx; ring
  · unfold fy; field_simp; ring
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hp) (by linarith)

theorem solution_boundary (c d x y : ℝ) :
    fx d x y + fy c x y = (x+y)*(1-d-(x+y))+y*(d-(c-1)*x) := by
  unfold fx fy; ring

theorem solution_inward (c d x y h : ℝ) (h1 : 0<h) (h2 : 1-d<h)
    (hy : 0≤y) (hx : d≤(c-1)*x) (hs : x+y=h) :
    fx d x y + fy c x y < 0 := by
  rw [solution_boundary, hs]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h1 (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos hy (by linarith))

theorem solution_not_uniform :
    window 2 (4/5) (1/4) ∧
    0 < fx (1/4) (1/20) (3/4) + fy 2 (1/20) (3/4) := by norm_num [window, fx, fy]

theorem solution_ratio (c d x y : ℝ) (hx : 0<x) (hy : 0<y) :
    fy c x y / y - fx d x y / x = d-(c-1)*x := by
  unfold fx fy; field_simp; ring

theorem solution_threshold (c h : ℝ) (hc : 1<c) :
    (∃ d, window c h d) ↔ 1/c < h := by
  have pos : 0<c := by linarith
  have up : 0 < 1-1/c := sub_pos.mpr ((div_lt_one pos).mpr hc)
  constructor
  · rintro ⟨d,_,lo,hi⟩; linarith
  · intro ht
    obtain ⟨d,hd,hu⟩ := exists_between
      (show max 0 (1-h)<1-1/c from max_lt up (by linarith))
    exact ⟨d,lt_of_le_of_lt (le_max_left _ _) hd,lt_of_le_of_lt (le_max_right _ _) hd,hu⟩

theorem solution_mixed_face (c d x y : ℝ) (hx : 0≤x) (hy : 0≤y)
    (hb : x+y ≤ 1-d) (hi : d ≤ (c-1)*x) :
    0 ≤ fx d x y ∧ fy c x y ≤ y*(1-d-(x+y)) := by
  constructor
  · exact mul_nonneg hx (by linarith)
  · exact mul_le_mul_of_nonneg_left (by linarith) hy

theorem solution_upper_endpoint (c d x : ℝ) (hd : d=(c-1)*(1-d))
    (hc : 1<c) (hx : x<1-d) : 0 < d-(c-1)*x := by
  have h := mul_lt_mul_of_pos_left hx (sub_pos.mpr hc)
  linarith

theorem solution_no_pure_terminal (y I : ℝ) (hy : 0<y) :
    0 < y * Real.exp I := by positivity

theorem solution_triangular (r c d : ℝ) :
    (-d)*(-r)-0*(-r*c) = d*r ∧ -d+(-r) = -(d+r) := by constructor <;> ring

theorem solution_not_diagonal : -(1:ℝ)*2 ≠ 0 := by norm_num

theorem solution_convexity_error :
    fx (1/4) (1/4) 0 > (fx (1/4) 0 0 + fx (1/4) (1/2) 0)/2 := by norm_num [fx]

theorem solution_coercivity_counter : (1:ℝ)/10+1/10+1/2 < 1/10+1 := by norm_num

theorem solution_coercivity (x y B u : ℝ) (hx : 0≤x) (hy : 0≤y) :
    B/2*u^2 ≤ x+y+B*u^2/2 := by linarith

theorem solution_fixed_state (B A u v : ℝ) :
    (B*u^2/2-A*u)-(B*v^2/2-A*v) = B/2*(u-v)^2+(B*v-A)*(u-v) := by ring

end BioProblems.Proofs.MelanomaWindowBarrier
