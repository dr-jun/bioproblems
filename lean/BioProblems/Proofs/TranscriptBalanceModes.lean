import BioProblems.Statements.TranscriptBalanceModes
open BioProblems.Statements.TranscriptBalanceModes

namespace BioProblems.Proofs.TranscriptBalanceModes

/- PMC9023291 · Eq. (1), Fig. 2 and Fig. 7A, MMI1 and essentiality test · https://pmc.ncbi.nlm.nih.gov/articles/PMC9023291/ -/
theorem solution_totals (s k h p q g x y z : ℝ) :
    (s-k*x*y+(h+q)*z-x)+(k*x*y-(h+p+q)*z) = s-x-p*z ∧
    (1-k*x*y+(h+p)*z-g*y)+(k*x*y-(h+p+q)*z) = 1-g*y-q*z := by
  constructor <;> ring

theorem solution_strict (k p q c g s x y : ℝ)
    (hk : 0 < k) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hg : 0 < g)
    (h : x < y) (hy : p*y ≤ s) (hz : q*y ≤ 1) :
    steadyResidual k p q c g s y < steadyResidual k p q c g s x := by
  have l := mul_le_mul (show s-p*y ≤ s-p*x by nlinarith)
      (show 1-q*y ≤ 1-q*x by nlinarith) (sub_nonneg.mpr hz)
      (show 0 ≤ s-p*x by nlinarith)
  unfold steadyResidual
  nlinarith [mul_le_mul_of_nonneg_left l hk.le, mul_lt_mul_of_pos_left h (mul_pos hc hg)]

theorem solution_area_columns (a b p q g h : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) :
    -1-b-g-a+a+b < 0 ∧ -1-b-(h+p+q)+(h+p)+b < 0 ∧
    -g-a-(h+p+q)+(h+q)+a < 0 := by
  constructor
  · linarith
  constructor <;> linarith


theorem solution_symmetric_split (k h p q x y u v : ℝ) :
    (k*x*y-(h+p+q)*u)-(k*x*y-(h+p+q)*v) = -(h+p+q)*(u-v) := by ring

end BioProblems.Proofs.TranscriptBalanceModes
