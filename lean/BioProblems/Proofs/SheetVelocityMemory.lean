import BioProblems.Statements.SheetVelocityMemory
open BioProblems.Statements.SheetVelocityMemory

namespace BioProblems.Proofs.SheetVelocityMemory

/- PMC9523412 · Computational model, speed update and Fig. 5A,D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9523412/ -/
theorem solution_forcing (v u : ℕ → ℝ) (p : ℝ)
    (h : ∀ n, v (n+1)=updateV p (v n) (u n)) (n : ℕ) :
    v n = p^n*v 0 + (1-p)*∑ i ∈ Finset.range n, p^(n-1-i)*u i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : (∑ i ∈ Finset.range n, p^(n+1-1-i)*u i) =
        p*∑ i ∈ Finset.range n, p^(n-1-i)*u i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hh := Finset.mem_range.mp hi
      rw [show n+1-1-i=n-1-i+1 by omega,pow_succ]
      ring
    rw [h,ih,Finset.sum_range_succ,key,show n+1-1-n=0 by omega,pow_zero,pow_succ]
    unfold updateV
    ring

theorem solution_alignment (x y : ℝ) (hn : 0 < x^2+y^2) :
    1/2 ≤ x/Real.sqrt (x^2+y^2) ↔ aligned x y := by
  have hp := Real.sqrt_pos.2 hn
  have he := Real.sq_sqrt hn.le
  rw [le_div_iff₀ hp]
  unfold aligned
  constructor
  · intro h
    constructor
    · linarith
    · nlinarith [pow_le_pow_left₀ hp.le (show Real.sqrt (x^2+y^2) ≤ 2*x by linarith) 2]
  · rintro ⟨hx,hy⟩
    nlinarith

theorem solution_reversal :
    0 < 2*(4/5:ℝ)^3-1 ∧ 2*(4/5:ℝ)^4-1 < 0 := by norm_num

theorem solution_identification (p v c e a : ℝ) :
    updateV p v (c+e)=updateV p v ((c+a)+(e-a)) := by unfold updateV; ring

end BioProblems.Proofs.SheetVelocityMemory
