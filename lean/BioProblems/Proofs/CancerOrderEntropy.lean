import BioProblems.Statements.CancerOrderEntropy
open BioProblems.Statements.CancerOrderEntropy

namespace BioProblems.Proofs.CancerOrderEntropy

/- PMC6612861 · §§2.1–2.4, Eqs. (1)–(12), Fig. 1b · https://pmc.ncbi.nlm.nih.gov/articles/PMC6612861/ -/
theorem solution_linear_extension {α : Type} (r : α → α → Prop) (pos : α → ℕ) :
    respects r pos ↔ ∀ i j, pos i < pos j → ¬ r j i := by
  constructor
  · exact fun h i j lt hji => (not_le_of_gt lt) (h j i hji)
  · exact fun h i j hij => le_of_not_gt (fun hh => h j i hh hij)

theorem solution_incomparable :
    respects (fun x y : ℕ => x=y) id ∧ ¬ (∀ i j : ℕ, i ≤ j → i=j) := by
  refine ⟨nonvacuous,fun h => ?_⟩
  exact Nat.zero_ne_one (h 0 1 (by decide))

theorem solution_terminal (I : Finset ℕ) :
    (I.filter fun j => j ∉ I) = ∅ := by simp

theorem solution_first (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a/(a+b) + b/(a+b)=1 ∧ a/0+b/0≠1 := by
  rw [← add_div,div_self (by positivity : a+b≠0)]
  norm_num

theorem solution_step {ι : Type} (I : Finset ι) (w f : ι → ℝ)
    (hw : 0 < ∑ i ∈ I, w i) (h : ∀ i ∈ I, f i = 1) :
    (∑ i ∈ I, w i / (∑ j ∈ I, w j) * f i) = 1 := by
  calc
    _ = ∑ i ∈ I, w i / (∑ j ∈ I, w j) := Finset.sum_congr rfl fun i hi => by rw [h i hi,mul_one]
    _ = 1 := by rw [← Finset.sum_div,div_self hw.ne']

theorem solution_tree {α : Type} (endAt : ℕ) (next : α → Finset α)
    (w : α → α → ℝ) (total : ℕ → α → ℝ)
    (base : ∀ x, total 0 x = 1)
    (positive : ∀ k, k < endAt → ∀ x, 0 < ∑ j ∈ next x, w x j)
    (recur : ∀ k, k < endAt → ∀ x, total (k+1) x =
      ∑ i ∈ next x, (w x i)/(∑ j ∈ next x, w x j) * total k i) :
    ∀ k, k ≤ endAt → ∀ x, total k x = 1 := by
  intro k
  induction k with
  | zero => exact fun _ => base
  | succ k ih =>
    intro hk x
    rw [recur k hk]
    exact solution_step (next x) (w x) (total k) (positive k hk x)
      (fun i _ => ih (by omega) i)

theorem solution_entropy_bounds {ι : Type} (I : Finset ι) (p : ι → ℝ)
    (h : ∀ i ∈ I, 0 < p i) (hs : ∑ i ∈ I, p i = 1)
    (n : ℝ) (hn : 0 < n) (hc : (I.card:ℝ) ≤ n) :
    0 ≤ entropy I p ∧ entropy I p ≤ Real.log n := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    have hi' : p i ≤ 1 := by
      rw [← hs]
      exact Finset.single_le_sum (fun j hj => (h j hj).le) hi
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (h i hi).le
      (Real.log_nonpos (h i hi).le hi'))
  · have key (i : ι) (hi : i ∈ I) :
        -(p i * Real.log (p i)) ≤ p i * Real.log n + (1/n - p i) := by
      have hp := h i hi
      have u := Real.log_le_sub_one_of_pos (show 0 < (n*p i)⁻¹ by positivity)
      rw [Real.log_inv, Real.log_mul hn.ne' hp.ne'] at u
      have w := mul_le_mul_of_nonneg_left u hp.le
      have e : p i*((n*p i)⁻¹ - 1) = 1/n-p i := by field_simp
      linarith
    apply le_trans (Finset.sum_le_sum key)
    rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,Finset.sum_sub_distrib,
        Finset.sum_const,nsmul_eq_mul,hs]
    have h1 : (I.card:ℝ) * (1/n) ≤ 1 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ hn,one_mul]
      exact hc
    linarith

theorem solution_uniform {ι : Type} (I : Finset ι) (hp : 0 < (I.card:ℝ)) :
    entropy I (fun _ => 1 / (I.card:ℝ)) = Real.log (I.card:ℝ) := by
  simp only [entropy, Finset.sum_const,nsmul_eq_mul,one_div,Real.log_inv]
  field_simp

theorem solution_chain :
    entropy ({0} : Finset ℕ) (fun _ => 1) = 0 := by simp [entropy]

theorem solution_enabled {α : Type} [PartialOrder α] (U : Finset α)
    (h : U.Nonempty) : ∃ i ∈ U, ∀ j ∈ U, ¬ j < i := by
  obtain ⟨i,hi,hmin⟩ := U.exists_minimal h
  exact ⟨i,hi,fun j hj lt => lt.not_ge (hmin hj lt.le)⟩

end BioProblems.Proofs.CancerOrderEntropy
