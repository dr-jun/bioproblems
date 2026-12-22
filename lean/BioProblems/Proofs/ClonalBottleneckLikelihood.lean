import BioProblems.Statements.ClonalBottleneckLikelihood

noncomputable section
namespace BioProblems.Proofs.ClonalBottleneckLikelihood
open BioProblems.Statements.ClonalBottleneckLikelihood

theorem solution_exact_decrease {k : ℝ} (hk : 0<k) : top k/bottom k < 1 := by
  have h : bottom k-top k=8*(k+1)*(22*k^3+60*k^2+44*k+9) := by unfold bottom top; ring
  have ht : 0 < bottom k-top k := by rw [h]; positivity
  rw [div_lt_one (by unfold bottom; positivity)]
  linarith

theorem solution_exact_max {L : ℕ → ℝ} (hp : ∀ k, 0<L k)
    (hs : ∀ k : ℕ, 1≤k → L (k+1) = L k * (top k/bottom k)) (n : ℕ) (hn : 1≤n) :
    L n ≤ L 1 := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [hs n hn]
    have h : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    exact (mul_lt_of_lt_one_right (hp n) (solution_exact_decrease h)).le.trans ih

theorem solution_relaxed {D : ℝ} (h : 1/8<D) (l : D<1/6) :
    3 < 1/(2*D) ∧ 1/(2*D) < 4 := by
  have hp : 0<2*D := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem solution_information {k n : ℝ} (hk : 0<k) (hn : 0<n) :
    1/(k/(2*n^2))=2*n^2/k ∧ (1:ℝ)/(2*4^2) ≠ 2*4^2/1 := by
  constructor
  · field_simp
  · norm_num

theorem solution_growth_units {d se t : ℝ} (hs : 0<se) (ht : 0<t) (a : ℝ) :
    (d+a*se)/se/t = (d/se+a)/t ∧
    ((1:ℝ)/2+1*2)/2 ≠ (1/2+1)/2 := by
  constructor
  · field_simp
  · norm_num

end BioProblems.Proofs.ClonalBottleneckLikelihood
