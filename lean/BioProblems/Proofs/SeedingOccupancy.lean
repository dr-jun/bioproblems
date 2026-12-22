import BioProblems.Statements.SeedingOccupancy
open BioProblems.Statements.SeedingOccupancy

namespace BioProblems.Proofs.SeedingOccupancy

/- PMC4577840 · Quantification of intrathymic niches and Statistical analysis, missing-tag simulation · https://pmc-oa-opendata.s3.amazonaws.com/PMC4577840.1/PMC4577840.1.xml -/
theorem solution_identifiable (n : ℕ) (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) (i : Fin n) :
    StrictAnti (absentMean n p) := by
  intro a b h
  unfold absentMean
  apply Finset.sum_lt_sum_of_nonempty
  · exact ⟨i, Finset.mem_univ _⟩
  intro j _
  exact pow_lt_pow_right_of_lt_one₀ (sub_pos.mpr (hp j).2) (by linarith [(hp j).1]) h
theorem solution_covariance (p q : ℝ) (h : 0 ≤ p) (k : 0 ≤ q)
    (g : p+q ≤ 1) (m : ℕ) : (1-p-q)^m ≤ (1-p)^m*(1-q)^m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by nlinarith [mul_nonneg h k]) _
theorem solution_false_stop (p : Fin 5 → ℝ) (hp : ∀ i, p i ∈ Set.Ioo (0:ℝ) 1) :
    0 < ∏ i, (1-p i)^10000 := by
  exact Finset.prod_pos (fun i _ => pow_pos (sub_pos.mpr (hp i).2) _)
theorem solution_variance_bound (n : ℕ) (p : Fin n → ℝ) (m : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i j, i ≠ j → p i+p j ≤ 1) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, ((1-p i-p j)^m-(1-p i)^m*(1-p j)^m) ≤ 0 := by
  refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j hj => sub_nonpos.mpr ?_))
  exact solution_covariance _ _ (hp i) (hp j) (hs i j (Ne.symm (Finset.mem_erase.mp hj).1)) m
theorem solution_inversion (n : ℕ) (x : Fin n → ℝ) (h : Function.Injective x)
    (a b : Fin n → ℝ)
    (e : ∀ j : Fin n, (∑ i, a i*x i^(j:ℕ))=∑ i, b i*x i^(j:ℕ)) : a=b := by
  have g : (fun i => a i-b i) = (0 : Fin n → ℝ) := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero h
    intro j
    simp only [sub_mul,Finset.sum_sub_distrib,e j,sub_self]
  exact funext (fun i => sub_eq_zero.mp (congrFun g i))

end BioProblems.Proofs.SeedingOccupancy
