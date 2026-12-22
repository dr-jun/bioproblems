import BioProblems.Statements.TumourCloneLikelihood

noncomputable section
namespace BioProblems.Proofs.TumourCloneLikelihood
open BioProblems.Statements.TumourCloneLikelihood

theorem solution_mixture {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (h : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (B : ℝ) (hu : ∀ i, f i ≤ B) :
    ∑ i, p i * f i ≤ B := by
  calc
    _ ≤ ∑ i, p i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu i) (h i)
    _ = B := by rw [← Finset.sum_mul, hs, one_mul]
theorem solution_support {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (h : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (B : ℝ) (hu : ∀ i, f i ≤ B)
    (he : ∑ i, p i * f i = B) (j : ι) (hj : 0 < p j) : f j = B := by
  by_contra hn
  have ht : ∑ i, p i * f i < ∑ i, p i * B :=
    Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hu i) (h i))
      ⟨j,Finset.mem_univ j,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hu j) hn) hj⟩
  rw [← Finset.sum_mul,hs,one_mul,he] at ht
  exact lt_irrefl B ht
theorem solution_ambiguity (p q : ℝ) (hp : 0<p) (hq : p<q) (hn : p+q<1) :
    0 < q-p ∧ 0 < 1-p-(q-p) ∧
    alleles 1 0 p q = alleles 1 0 p (q-p) ∧
    alleles 0 1 p q = alleles 1 1 p (q-p) ∧ 1-p-q ≠ 1-p-(q-p) := by
  unfold alleles
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith
theorem solution_stopping_counter :
    ((-8:ℝ)-(-10))/(-10) < 1/1000 ∧ relative (-10) (-8) = 1/5 := by
  norm_num [relative]
theorem solution_correct_stop (a b e : ℝ) :
    relative a b < e ↔ b-a < e * max 1 |a| := by
  exact div_lt_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
theorem solution_log_input_error : (7/8:ℝ)^2 > 3/4 := by norm_num
theorem solution_binomial_peak (x r t : ℝ) (ht : 0<t) (hu : t<1) :
    x/t-(r-x)/(1-t) = (x-r*t)/(t*(1-t)) := by
  have hn : 0 < 1-t := by linarith
  field_simp
  ring

end BioProblems.Proofs.TumourCloneLikelihood
