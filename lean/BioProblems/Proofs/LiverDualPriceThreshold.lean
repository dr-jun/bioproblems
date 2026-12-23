import BioProblems.Statements.LiverDualPriceThreshold
open BioProblems.Statements.LiverDualPriceThreshold

namespace BioProblems.Proofs.LiverDualPriceThreshold

/- PMC12078126 · Partitioned survival model and results, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12078126/ -/
theorem solution_positive (w c e : ℝ) (h : 0 < e) :
    0 ≤ gain w c e ↔ c/e ≤ w := by
  rw [div_le_iff₀ h]
  exact sub_nonneg

theorem solution_negative (w c e : ℝ) (h : e < 0) :
    0 ≤ gain w c e ↔ w ≤ c/e := by
  rw [le_div_iff_of_neg h]
  exact sub_nonneg

theorem solution_zero (w c : ℝ) : 0 ≤ gain w c 0 ↔ c ≤ 0 := by
  simp [gain]

/-- Sharp lower and upper margins for closed rounding boxes. -/
theorem solution_box (w c e r s : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ d q : ℝ, c-r ≤ d → d ≤ c+r → e-s ≤ q → q ≤ e+s → 0 < gain w d q)
    ↔ 0 < gain w (c+r) (e-s) := by
  constructor
  · intro h
    exact h (c+r) (e-s) (by linarith) le_rfl le_rfl (by linarith)
  · intro h d q _ hd hq _
    unfold gain at *
    linarith [mul_le_mul_of_nonneg_left hq hw]

theorem solution_china_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_china0 w ↔ (0) ≤ w ∧ w ≤ (238105/17) := by
  unfold best_china0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_china_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_china1 w ↔ (238105/17) ≤ w := by
  unfold best_china1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_us_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_us0 w ↔ (0) ≤ w ∧ w ≤ (4635024/17) := by
  unfold best_us0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_us_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_us1 w ↔ (4635024/17) ≤ w := by
  unfold best_us1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc0x0 w ↔ (0) ≤ w ∧ w ≤ (2488058/17) := by
  unfold best_disc0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc0x1 w ↔ (2488058/17) ≤ w := by
  unfold best_disc0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc1x0 w ↔ (0) ≤ w ∧ w ≤ (6407421/34) := by
  unfold best_disc1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc1x1 w ↔ (6407421/34) ≤ w := by
  unfold best_disc1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc2x0 w ↔ (0) ≤ w ∧ w ≤ (3919369/17) := by
  unfold best_disc2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc2x1 w ↔ (3919369/17) ≤ w := by
  unfold best_disc2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc3x0 w ↔ (0) ≤ w ∧ w ≤ (2521613/17) := by
  unfold best_disc3x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc3x1 w ↔ (2521613/17) ≤ w := by
  unfold best_disc3x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc4x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc4x0 w ↔ (0) ≤ w ∧ w ≤ (2525617/17) := by
  unfold best_disc4x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_disc4x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_disc4x1 w ↔ (2525617/17) ≤ w := by
  unfold best_disc4x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_partition (p o : ℝ) :
    (0 ≤ p ∧ 0 ≤ o-p ∧ 0 ≤ 1-o ∧ p+(o-p)+(1-o)=1) ↔
      0 ≤ p ∧ p ≤ o ∧ o ≤ 1 := by
  simp only [sub_nonneg,show p+(o-p)+(1-o)=1 by ring,and_true]

theorem solution_price_region (c q a b x y w : ℝ) :
    (0 ≤ gain w (c-a*x-b*y) q ↔ c-w*q ≤ a*x+b*y) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_discount (a d q w : ℝ) (ha : 0 < a) :
    (0 ≤ gain w (9270048/100 - a*d) q ↔ (9270048/100-w*q)/a ≤ d) := by
  rw [div_le_iff₀ ha]
  unfold gain
  constructor <;> intro h <;> nlinarith

theorem solution_grid (q : ℝ) (h : 339/1000 ≤ q ∧ q ≤ 341/1000) :
    gain 150000 (7838738/100) q < 0 ∧
    gain 150000 (6407421/100) q < 0 ∧
    0 < gain 150000 (4976116/100) q ∧
    0 < gain 150000 (5043226/100) q ∧
    0 < gain 150000 (5051234/100) q := by
  unfold gain
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem solution_linear_prices_counter (c a : ℝ)
    (h : c-3*a/10 ≥ 49761155/1000)
    (h' : c-a/10 ≥ 78387375/1000) :
    64074215/1000 < c-2*a/10 := by linarith

theorem solution_midpoint (c a : ℝ) :
    c-2*a/10 = ((c-3*a/10)+(c-a/10))/2 ∧
    ((4976116:ℝ)/100+7838738/100)/2=6407427/100 := by
  constructor <;> ring

theorem solution_implied (q : ℝ) (h : 339/1000 ≤ q ∧ q ≤ 341/1000) :
    gain 100000 (4976116/100) q < 0 ∧
    gain 150000 (9270048/100) q < 0 := by
  unfold gain
  constructor <;> linarith

end BioProblems.Proofs.LiverDualPriceThreshold
