import BioProblems.Statements.PressorProbit
open BioProblems.Statements.PressorProbit

namespace BioProblems.Proofs.PressorProbit

/- PMC8312548 · Statistical Analysis, Results, Table 1, Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8312548/ -/
theorem solution_inverse (F : ℝ → ℝ) (h : StrictMono F) (a b d z : ℝ) (hb : 0 < b) :
    reaches F a b d (F z) ↔ d = (z-a)/(40*b) := by
  unfold reaches
  rw [h.injective.eq_iff, eq_div_iff (by positivity : (40:ℝ)*b ≠ 0)]
  constructor <;> intro e <;> linarith

theorem solution_caption (F : ℝ → ℝ) (a b d : ℝ) (h : reaches F a b d (95/100)) :
    ¬ reaches F a b d (90/100) := by
  unfold reaches at *
  intro e
  linarith

theorem solution_order (F : ℝ → ℝ) (h : StrictMono F) (a b x y : ℝ) (hb : 0 < b)
    (p : reaches F a b x (90/100)) (q : reaches F a b y (95/100)) : x < y := by
  have m : F (a + b*(40*x)) < F (a + b*(40*y)) := by
    unfold reaches at *
    rw [p,q]
    norm_num
  have n := h.lt_iff_lt.mp m
  by_contra! e
  nlinarith [mul_le_mul_of_nonneg_left e hb.le]

theorem solution_curvature (w v u t : ℝ) (hw : 0 < w) (hv : 0 < v)
    (h : u ≠ 0 ∨ t ≠ 0) : 0 < w*u^2 + v*(u+t)^2 := by
  by_cases hu : u = 0
  · subst u
    have ht := h.resolve_left (by simp)
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, mul_zero, zero_add]
    positivity
  · positivity

theorem solution_recomputed (x y z : ℝ)
    (h : x < 3863/100000) (g : y < 8774/100000) (k : 10164/100000 < z) :
    x < 415/10000 ∧ y < 965/10000 ∧ 975/10000 < z := by
  constructor
  · linarith
  constructor <;> linarith

end BioProblems.Proofs.PressorProbit
