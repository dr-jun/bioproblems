import BioProblems.Statements.TumorSamplingDesign
open BioProblems.Statements.TumorSamplingDesign

namespace BioProblems.Proofs.TumorSamplingDesign

/- PMC4830216 · Modeling approach Eq. 1, Figs. 2–3, Results and discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC4830216/ -/
theorem solution_contrast : (0:ℝ)<17/729 ∧ (17:ℝ)/729<17/361 := by norm_num
theorem solution_limit (N n q : ℕ) (hn : n≤N) :
    N-n < q ↔ N < n+q := by omega
theorem solution_miss_step (N n q : ℝ) (h : q<N) (hn : 0<n) :
    (N-n-q)/(N-q)<1 := by
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  linarith
theorem solution_minimax {I : Type} [Fintype I] (hit : I→ℝ) (q : ℝ)
    (h : ∑ i,hit i=q) [Nonempty I] :
    ∃ i, (Fintype.card I : ℝ)*hit i ≤ q := by
  by_contra! ha
  have hx := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=I))
    (fun i _ => ha i)
  rw [← Finset.mul_sum, h,Finset.sum_const, Finset.card_univ,nsmul_eq_mul] at hx
  exact (lt_irrefl _ hx)
theorem solution_cross_window (L d : ℕ) (h : 2*d<L) :
    0 < (L-2*d)^2 := by exact pow_pos (Nat.sub_pos_of_lt h) _
theorem solution_repeated (x : ℝ) (h : 0<x) (k : ℕ) :
    1-(1-x)^(k+1) - (1-(1-x)^k) = x*(1-x)^k ∧
    (1-x)^(k+1) < (1-x)^k ↔ (1-x)^k>0 := by
  rw [pow_succ]
  have e : 1-(1-x)^k*(1-x)-(1-(1-x)^k)=x*(1-x)^k := by ring
  rw [and_iff_right e]
  constructor
  · intro g
    by_contra! hh
    nlinarith [mul_nonpos_of_nonneg_of_nonpos h.le hh]
  · intro hh
    nlinarith [mul_pos h hh]

end BioProblems.Proofs.TumorSamplingDesign
