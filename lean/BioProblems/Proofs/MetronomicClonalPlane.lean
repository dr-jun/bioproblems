import BioProblems.Statements.MetronomicClonalPlane
open BioProblems.Statements.MetronomicClonalPlane

namespace BioProblems.Proofs.MetronomicClonalPlane

/- PMC8125381 · §§2.2, 3, Figs S3–S4 (cancers-13-02239-s001.zip, SHA256 98433fe85bf1710ab53f959d1908d446a32f828cd059f79cb6ebf2be4e6ec54e) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8125381/ -/
theorem solution_classify (a b u l x y : ℝ) (ha : 0 < a) (hb : 0 < b) :
    fx a u x y = 0 ∧ fy b l x y = 0 ↔
    (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = u ∧ y = 0) ∨
    ((l-1)*x = 1-u ∧ y = u-x) := by
  unfold fx fy
  simp only [mul_eq_zero, ha.ne', hb.ne', false_or]
  constructor
  · rintro ⟨hx|hx,hy|hy⟩
    · exact .inl ⟨hx,hy⟩
    · subst x
      right; left; exact ⟨rfl,by linarith⟩
    · right; right; left; exact ⟨by linarith,hy⟩
    · right; right; right; constructor <;> linarith
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩|⟨hx,hy⟩)
    · exact ⟨.inl hx,.inl hy⟩
    · subst x; exact ⟨.inl rfl,.inr (by linarith)⟩
    · exact ⟨.inr (by linarith),.inl hy⟩
    · exact ⟨.inr (by linarith),.inr (by linarith)⟩

theorem solution_coexistence (l u : ℝ) (hl : 1 < l) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = u ∧ l*x+y = 1) ↔
    u < 1 ∧ 1 < l*u := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl,h⟩
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hl) hx,mul_pos (sub_pos.mpr hl) hy]
  · rintro ⟨hu,hv⟩
    have hp := sub_pos.mpr hl
    refine ⟨(1-u)/(l-1),(l*u-1)/(l-1),div_pos (by linarith) hp,
      div_pos (by linarith) hp,?_,?_⟩ <;> field_simp <;> ring

theorem solution_saddle (a b l x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 1 < l) (hx : 0 < x) (hy : 0 < y) :
    (-a*x)*(-b*y) - (-a*x)*(-b*l*y) < 0 := by
  have h : 0 < a*b*x*y*(l-1) := by have := sub_pos.mpr hl; positivity
  linarith

theorem solution_potential (a b l u x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 0 < l) (h : inPlane x y) :
    (l*x+l*y-l*u)*fx a u x y + (l*x+y-1)*fy b l x y ≤ 0 ∧
    ((l*x+l*y-l*u)*fx a u x y + (l*x+y-1)*fy b l x y = 0 ↔
     fx a u x y = 0 ∧ fy b l x y = 0) := by
  obtain ⟨hx,hy,_⟩ := h
  have he : (l*x+l*y-l*u)*fx a u x y + (l*x+y-1)*fy b l x y =
      -(l*a*x*(u-x-y)^2 + b*y*(1-l*x-y)^2) := by unfold fx fy; ring
  rw [he]
  have h1 : 0 ≤ l*a*x*(u-x-y)^2 := by positivity
  have h2 : 0 ≤ b*y*(1-l*x-y)^2 := by positivity
  refine ⟨by linarith,?_⟩
  rw [neg_eq_zero, add_eq_zero_iff_of_nonneg h1 h2]
  simp [fx,fy,hl.ne',ha.ne',hb.ne']

theorem solution_face (a b l u x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 1 ≤ l) (hu : u ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 1) :
    fx a u x y + fy b l x y ≤ 0 := by
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith))

theorem solution_threshold (l u x y : ℝ) (hl : 1 < l) (hu : l*u ≤ 1) (hy : 0 < y) :
    0 < (1-l*x-y) - l*(u-x-y) := by
  nlinarith [mul_pos (sub_pos.mpr hl) hy]

theorem solution_axis_counter (a b : ℝ) :
    inPlane (1/4) 0 ∧ 2*(1/4 : ℝ) < 1 ∧
    fx a (1/4) (1/4) 0 = 0 ∧ fy b 2 (1/4) 0 = 0 ∧ (0 : ℝ) ≠ 1 := by
  norm_num [inPlane,fx,fy]

theorem solution_high_corrected (a b l u x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : 1 < l) (hu : l*u ≤ 1) (hx : 0 ≤ x) (hy : 0 < y)
    (hf : fx a u x y = 0) (hg : fy b l x y = 0) : x = 0 ∧ y = 1 := by
  have h := (solution_classify a b u l x y ha hb).mp ⟨hf,hg⟩
  rcases h with h|h|h|h
  · exact False.elim (hy.ne' h.2)
  · exact h
  · exact False.elim (hy.ne' h.2)
  · have h1 : l*x+y = 1 := by linarith [h.1,h.2]
    rcases hx.eq_or_lt with hz|hp
    · subst x; exact ⟨rfl,by linarith⟩
    have ht := (solution_coexistence l u hl).mp ⟨x,y,hp,hy,by linarith [h.2],h1⟩
    exact False.elim (not_lt.mpr hu ht.2)

theorem solution_drug (u v C : ℝ) (hu : 0 < u) (hv : 0 < v) (hc : 0 ≤ C) :
    ∀ D : ℝ, max (C-D) 0 / u - D/v = 0 ↔ D = v*C/(u+v) := by
  intro D
  have hp : 0 < u+v := by positivity
  by_cases h : D ≤ C
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ C-D),sub_eq_zero,div_eq_div_iff hu.ne' hv.ne',
      eq_div_iff hp.ne']
    constructor <;> intro hh <;> linarith
  · rw [max_eq_right (by linarith : C-D ≤ 0),zero_div,sub_eq_zero,eq_div_iff hp.ne']
    have hd : 0 < D := by linarith
    constructor
    · intro he
      exact False.elim ((div_pos hd hv).ne he)
    · intro he
      nlinarith [mul_pos hd hu,mul_pos (show 0 < D-C by linarith) hv]

theorem solution_threshold_translation (a b r d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) :
    1 < (1+r/b)*(1-d/a) ↔ d < a*r/(b+r) := by
  have hp : 0 < b+r := by positivity
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_axis_drift (l u x : ℝ) (hu : l*u = 1) :
    1-l*x = l*(u-x) := by linarith

theorem solution_ratio (a b u x y l : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    fx a u x y / (a*x) - fy b l x y / (b*y) = u-1+(l-1)*x := by
  unfold fx fy; field_simp; ring

theorem solution_suppression (b y x l : ℝ) (hb : 0 < b) (hy : 0 < y) :
    fy b l x y ≤ 0 ↔ 1-y ≤ l*x := by
  have h : 0 < b*y := by positivity
  unfold fy
  constructor
  · intro ht
    by_contra! hc
    exact (not_lt.mpr ht) (mul_pos h (by linarith))
  · intro ht
    exact mul_nonpos_of_nonneg_of_nonpos h.le (by linarith)

end BioProblems.Proofs.MetronomicClonalPlane
