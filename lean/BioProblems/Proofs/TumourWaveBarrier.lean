import BioProblems.Statements.TumourWaveBarrier
open BioProblems.Statements.TumourWaveBarrier

namespace BioProblems.Proofs.TumourWaveBarrier

/- eq:1.3, eq:3.27, conj:3.14 (Conjecture 3.17), eq:3.30, Supplement S2 · https://arxiv.org/abs/2107.11106 -/
theorem solution_integral (n a b da db : ℝ) (h : db = a) :
    1-(-a+(1-n)*da)-db = 1-(1-n)*da ∧
    flux n (a/2) (b/2) = (n+flux n a b)/2 := by
  unfold flux
  subst db
  constructor <;> ring

theorem solution_barrier (n b k z : ℝ) (hn : 0 ≤ n)
    (hb : 0 ≤ b) (h : b*(1+k/2) ≤ 1)
    (hz : (1-n)*(1-z) ≤ k*n/2) : (1-n)*(1-b*z) ≤ 1-b := by
  have h1 := mul_le_mul_of_nonneg_left hz hb
  have h2 := mul_le_mul_of_nonneg_left h hn
  linarith

theorem solution_speed (s b a : ℝ) (h : s*(1-b) ≤ a*(1-a)) :
    4*s*(1-b) ≤ 1 := by nlinarith [sq_nonneg (2*a-1)]

theorem solution_comparison (n a B C r t : ℝ) (h : C<B) (hp : 0<flux n a B)
    (hr : 0<r) (h1 : r * flux n a B = t) :
    t < r * flux n a C ∧ 0 < flux n a C := by
  have hu : flux n a B < flux n a C := by unfold flux; linarith
  exact ⟨h1 ▸ mul_lt_mul_of_pos_left hu hr,lt_trans hp hu⟩

theorem solution_model_mismatch : (1:ℝ)-1/4 ≠ (1/4)*(1-1/4) ∧
    (1/4:ℝ)*(1-1/4) ≠ 1/4*(1-1/4-1/4) := by norm_num

end BioProblems.Proofs.TumourWaveBarrier
