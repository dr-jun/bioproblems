import BioProblems.Statements.TumourReactionCriterion
open BioProblems.Statements.TumourReactionCriterion

namespace BioProblems.Proofs.TumourReactionCriterion

/- PMC3256631 · §§3.1–3.2, Eqs. (9)–(30), Figs. 9–11, Conclusions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3256631/ -/
theorem solution_best (r q y : ℝ) (hq : 0 < q) :
    (r*(r/(2*q))-q*(r/(2*q))^2) - (r*y-q*y^2) = q*(y-r/(2*q))^2 := by
  field_simp
  ring
theorem solution_boundary (r q y : ℝ) (hr : r ≤ 0) (hq : 0 < q) (hy : 0 < y) :
    r*y-q*y^2 < 0 :=
  sub_neg.mpr ((mul_nonpos_of_nonpos_of_nonneg hr hy.le).trans_lt (by positivity))
theorem solution_substitution (x : ℝ) (h : 0 ≤ x) (u : x ≤ 2) :
    host (organ (1+x)) (tumour (1+x)) = 1+step x := by
  have hp : 0 < 12+9*x-x^2 := by nlinarith
  have hz : 0 < 9-(1+x) := by linarith
  rw [add_comm (1:ℝ) (step x), ← sub_eq_iff_eq_add]
  unfold step
  apply (eq_div_iff (show 36*(x+2)*(12+9*x-x^2) ≠ 0 by positivity)).mpr
  unfold host organ tumour
  field_simp
  ring
theorem solution_decay (x : ℝ) (h : 0 ≤ x) (u : x ≤ 2) :
    0 ≤ step x ∧ step x ≤ x/2 := by
  have hp : 0 < 12+9*x-x^2 := by nlinarith
  have hz : 0 < 36*(x+2)*(12+9*x-x^2) := by positivity
  have h3 : x^3 ≤ 2*x^2 := by nlinarith [mul_le_mul_of_nonneg_right u (sq_nonneg x)]
  have hn : 0 < 20+77*x+112*x^2-17*x^3 := by nlinarith
  unfold step
  refine ⟨div_nonneg (mul_nonneg h hn.le) hz.le,(div_le_iff₀ hz).mpr ?_⟩
  have hh : 0 ≤ 412+463*x+14*x^2-x^3 := by nlinarith
  linarith [mul_nonneg h hh]
theorem solution_iter (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (hu : f 0 ≤ 2)
    (he : ∀ n, f (n+1)=step (f n)) (n : ℕ) :
    0 ≤ f n ∧ f n ≤ 2*(1/2:ℝ)^n := by
  induction n with
  | zero => simpa using And.intro h0 hu
  | succ n ih =>
    have hk : f n ≤ 2 := ih.2.trans (mul_le_of_le_one_right (by norm_num)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    obtain ⟨hl,hr⟩ := solution_decay (f n) ih.1 hk
    rw [he,pow_succ]
    exact ⟨hl,by linarith [ih.2]⟩
theorem solution_limit (f : ℕ → ℝ) (h0 : 0 ≤ f 0) (hu : f 0 ≤ 2)
    (he : ∀ n, f (n+1)=step (f n)) :
    Filter.Tendsto f Filter.atTop (nhds 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)
  have hm : Filter.Tendsto (fun n : ℕ => 2*(1/2:ℝ)^n) Filter.atTop (nhds 0) := by
    simpa using ht.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm
    (fun n => (solution_iter f h0 hu he n).1) (fun n => (solution_iter f h0 hu he n).2)
theorem solution_threshold :
    host 2 1=1 ∧ organ 1=2 ∧ tumour 1=1 ∧ (7:ℝ)/4 < 10/5 ∧ (7:ℝ)/4 > 10/9 := by
  norm_num [host,organ,tumour]
theorem solution_wrong_cost : (10:ℝ)-1*1-3*1 ≠ 10-3*1-3*1 := by norm_num
theorem solution_cost_fix (T m a c x y q : ℝ) (hq : 0 < q) :
    T-a*x-c*y-m-2*q*((T-a*x-c*y-m)/(2*q))=0 := by field_simp; ring
theorem solution_limit_identity (d T g : ℝ) (ht : 0 < T) :
    d*T/(2*(d*((3:ℝ)-(3/T)*T)+g))=d*T/(2*g) := by
  rw [div_mul_cancel₀ _ ht.ne']
  ring
theorem solution_two_seeds : (0:ℝ) ≤ 7/3-1 ∧ (7:ℝ)/3-1 ≤ 2 ∧
    (0:ℝ) ≤ 32/15-1 ∧ (32:ℝ)/15-1 ≤ 2 := by norm_num
theorem solution_preserves (x : ℝ) (h : 0 ≤ x) (u : x ≤ 2) :
    0 < organ (1+x) ∧ 0 < tumour (1+x) ∧
    1 ≤ host (organ (1+x)) (tumour (1+x)) := by
  rw [solution_substitution x h u]
  have hz : 0 < 9-(1+x) := by linarith
  have hh : 0 < 10-(1+x) := by linarith
  unfold organ tumour
  exact ⟨by positivity,by positivity,le_add_of_nonneg_right (solution_decay x h u).1⟩

end BioProblems.Proofs.TumourReactionCriterion
