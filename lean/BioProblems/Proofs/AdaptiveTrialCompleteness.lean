import BioProblems.Statements.AdaptiveTrialCompleteness
open BioProblems.Statements.AdaptiveTrialCompleteness

namespace BioProblems.Proofs.AdaptiveTrialCompleteness

/- PMC5395089 · Eqs. (1)–(6), HT and Rao–Blackwell sections, Discussion on completeness of Sₙ · https://pmc.ncbi.nlm.nih.gov/articles/PMC5395089/ -/
theorem solution_mass (n : ℕ) (p : ℝ) (c : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.range (n+1), 0 < c k) :
    ∑ k ∈ Finset.range (n+1), c k * weight n k p * kernel n k c = 1 := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), p^k*(1-p)^(n-k)*(n.choose k : ℝ) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have h := hc k hk
      unfold weight kernel
      field_simp
    _ = (p+(1-p))^n := (add_pow _ _ _).symm
    _ = 1 := by simp
theorem solution_incomplete (n : ℕ) (c d : ℕ → ℝ)
    (hc : ∀ k ∈ Finset.range (n+1), 0 < c k)
    (hd : ∀ k ∈ Finset.range (n+1), 0 < d k) :
    kernel n 0 c ≠ 0 ∧ ∀ p q : ℝ,
      (∑ k ∈ Finset.range (n+1), c k * weight n k p * kernel n k c) -
      (∑ k ∈ Finset.range (n+1), d k * weight n k q * kernel n k d) = 0 := by
  constructor
  · have h := hc 0 (by simp)
    simp [kernel,h.ne']
  · intro p q
    rw [solution_mass _ _ _ hc,solution_mass _ _ _ hd,sub_self]
theorem solution_improvement (v w c : ℝ) (hc : 0 < c) (hw : 0 < w) :
    v - 2*(c/w)*c+(c/w)^2*w < v := by
  field_simp
  nlinarith [sq_pos_of_pos hc]
theorem solution_ht (p a : ℝ) (ha : 0 < a) : a*p*(1/a) = p := by field_simp
theorem solution_bias (p m k : ℝ) (hk : 0 < k) :
    m-p = -(k*p-k*m)/k := by field_simp; ring
theorem solution_rpw :
    (((1/6:ℝ)*(3/2)+(1/3)*1)/(1/6+1/3))=7/6 ∧
    (7/4:ℝ)/4+(7/6)/2>0 := by norm_num
theorem solution_allocation (n : ℕ) (K : ℝ) :
    (∑ _i ∈ Finset.range n, 1/K)=(n:ℝ)/K := by
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring
theorem solution_fixed_counter : (25:ℝ)/2≠1/2 := by norm_num
theorem solution_covariance_sum (n : ℕ) (p : ℝ) (hp : 0 < p) (h1 : p < 1)
    (f : ℕ → ℝ) (hf : ∀ k ∈ Finset.range (n+1), 0 ≤ f k) (hn : 0 < f n) :
    0 < ∑ k ∈ Finset.range (n+1), (n.choose k:ℝ)*weight n k p*f k := by
  have h := sub_pos.mpr h1
  apply Finset.sum_pos'
  · intro i hi
    have := hf i hi
    unfold weight
    positivity
  · refine ⟨n,by simp,?_⟩
    simp only [Nat.choose_self, Nat.cast_one,weight]
    positivity

end BioProblems.Proofs.AdaptiveTrialCompleteness
