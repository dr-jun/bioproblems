import BioProblems.Statements.SparseGrowthCone
open BioProblems.Statements.SparseGrowthCone

/- (CP), assumptions A1–A6 and C1–C3, full sparsity, pro1–pro2, coerc, growth, appendix.
   https://arxiv.org/src/2306.06389 -/
namespace BioProblems.Proofs.SparseGrowthCone
noncomputable section

theorem solution_missing_factor :
    (1:ℝ)*1*1^2 ≠ (1:ℝ)*1*(1-1)*1^2 := by norm_num

theorem solution_correct_dual (x y p r : ℝ) :
    p*(x*y^2) + r*(-x*y^2) = x*(p-r)*y^2 := by ring

theorem solution_norm_defect (b q z : ℝ) (hb : 0 < b) (hz : 0 ≤ z) (hu : z ≤ 1)
    (hc : 0 < z → 0 < b*z+q) (hzero : z=0 → q=0) :
    0 < b+q := by
  rcases hz.eq_or_lt with h|h
  · rw [hzero h.symm, add_zero]
    exact hb
  · nlinarith [hc h]

theorem solution_gap {l u b k w x : ℝ} (hk : 0 ≤ k) (h : Stationary l u b k w x)
    (y : ℝ) (hl : l ≤ y) (hu : y ≤ u) :
    b/2*(y-x)^2 ≤ (w*y+b/2*y^2+k*|y|)-(w*x+b/2*x^2+k*|x|) := by
  obtain ⟨_,_,r,ha,hb,hr,vi⟩ := h
  have hy : r*y ≤ |y| := by
    rcases le_total 0 y with h1|h1
    · rw [abs_of_nonneg h1]
      nlinarith
    · rw [abs_of_nonpos h1]
      nlinarith
  rw [← hr]
  linarith [vi y hl hu, mul_le_mul_of_nonneg_left hy hk]

theorem solution_zero_iff {l u b k w x : ℝ} (hl : l < 0) (hu : 0 < u)
    (hb : 0 < b) (hk : 0 ≤ k) (h : Stationary l u b k w x) :
    x=0 ↔ |w| ≤ k := by
  constructor
  · intro hx
    subst x
    obtain ⟨_,_,r,ha,hc,_,vi⟩ := h
    have he : w+k*r=0 := by
      rcases lt_trichotomy (w+k*r) 0 with ht|ht|ht
      · have hz := vi u (hl.le.trans hu.le) le_rfl
        linarith [mul_neg_of_neg_of_pos ht hu]
      · exact ht
      · have hz := vi l le_rfl (hl.le.trans hu.le)
        linarith [mul_neg_of_pos_of_neg ht hl]
    rw [abs_le]
    constructor <;> nlinarith
  · intro hw
    have h1 := solution_gap hk h 0 hl.le hu.le
    have h2 : -(k*|x|) ≤ w*x := by
      apply le_trans _ (neg_abs_le (w*x))
      rw [abs_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hw (abs_nonneg x))
    by_contra hn
    rw [abs_zero] at h1
    linarith [mul_pos hb (sq_pos_of_ne_zero hn)]

open Filter

/-- At zero control the subgradient graph is not the singleton cost value. -/
theorem solution_sign_graph : (1:ℝ) ≠ |(0:ℝ)| ∧
    ∀ y : ℝ, |(0:ℝ)| + 1*(y-0) ≤ |y| := by
  simp only [abs_zero, ne_eq, one_ne_zero, not_false_eq_true, sub_zero, one_mul,
    zero_add, true_and]
  exact le_abs_self

/-- Quadratic growth from normalized Taylor bounds. D indexes nonzero feasible
    displacements. The PDE argument supplies the compact remainder extraction:
    along almost-flat sequences, z is the squared norm of a weak critical limit,
    with positive second variation on each nonzero critical direction. -/
theorem solution_local_growth {D : Type*} (radius gap rem : D → ℝ)
    {b : ℝ} (hb : 0 < b) (hp : ∀ d, 0 < radius d)
    (taylor : ∀ d, (b + rem d) * (radius d)^2 ≤ 2 * gap d)
    (extract : ∀ d : ℕ → D, Tendsto (fun n => radius (d n)) atTop (nhds 0) →
      (∀ n, gap (d n) < 1 / ((n:ℝ)+1) * (radius (d n))^2) →
      ∃ (f : ℕ → ℕ) (z q : ℝ), StrictMono f ∧
        Tendsto (fun n => rem (d (f n))) atTop (nhds q) ∧
        0 ≤ z ∧ z ≤ 1 ∧ (0 < z → 0 < b*z+q) ∧ (z=0 → q=0)) :
    ∃ ε τ : ℝ, 0 < ε ∧ 0 < τ ∧ ∀ d, radius d < ε → τ * (radius d)^2 ≤ gap d := by
  by_contra! h
  have hpos (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
  choose d hd hg using fun n : ℕ => h _ _ (hpos n) (hpos n)
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun n => radius (d n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (hp (d n)).le) (fun n => (hd n).le)
  obtain ⟨f,z,q,hf,hq,hz,hu,hc,hzero⟩ := extract d hr hg
  have hh (n : ℕ) : b + rem (d (f n)) ≤ 2 * (1 / ((f n:ℝ)+1)) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (hp (d (f n))))
    rw [mul_assoc]
    exact (taylor _).trans (mul_le_mul_of_nonneg_left (hg _).le (by norm_num))
  have lim : b+q ≤ (2:ℝ)*0 := le_of_tendsto_of_tendsto'
    (tendsto_const_nhds.add hq) (tendsto_const_nhds.mul (ht.comp hf.tendsto_atTop)) hh
  linarith [solution_norm_defect b q z hb hz hu hc hzero]

end

end BioProblems.Proofs.SparseGrowthCone
