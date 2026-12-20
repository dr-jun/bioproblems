import BioProblems.Statements.ProgenitorLikelihood
open BioProblems.Statements.ProgenitorLikelihood

/- Equations (1)–(7), Propositions 2.1–2.2, Corollary 2.1, TROUPE.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12712906.1/PMC12712906.1.xml -/
namespace BioProblems.Proofs.ProgenitorLikelihood
noncomputable section

theorem solution_unbounded (L : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hn : ∀ r : ℝ, 0 ≤ L r) (M : ℝ) : ∃ r : ℝ, 0 < r ∧ M < score (L r) k r := by
  let r := (|M|+1)/k
  have h : k*r = |M|+1 := mul_div_cancel₀ _ hk.ne'
  refine ⟨r,div_pos (by positivity) hk,?_⟩
  unfold score
  linarith [hn r,le_abs_self M,abs_nonneg M]
theorem solution_repair (L : ℝ → ℝ) (k B r : ℝ) (hk : 0 < k)
    (hb : L r ≤ B) (h : score (L 0) (-k) 0 ≤ score (L r) (-k) r) :
    r ≤ (B-L 0)/(2*k) := by
  unfold score at h
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)
theorem solution_no_return (a b r t : ℝ) :
    r*Real.exp ((b-a)*t) = r*Real.exp (t*(b-a)) ∧
    ¬ r*Real.exp ((b-a)*t) < r*Real.exp (t*(b-a)) := by rw [mul_comm t]; simp
theorem solution_decay (α growth : ℝ) (h : growth < α) :
    Filter.Tendsto (fun t : ℝ => Real.exp ((growth-α)*t)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr h))

theorem solution_generator (a b r : ℝ) :
    HasDerivAt (fun t : ℝ => r * Real.exp ((b-a)*t)) ((b-a)*r) 0 := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    ((((hasDerivAt_id' (0:ℝ)).const_mul (b-a)).exp).const_mul r)
theorem solution_saturated (p k t : ℝ) (hp : 0 < p) (_hk : 0 < k) (ht : 0 < t) :
    p*(1-Real.exp (-k*t)) < p ∧ p*(1-Real.exp (-k*t)) < p*(1-Real.exp (-(k+1)*t)) := by
  have he := Real.exp_pos (-k*t)
  have hr : Real.exp (-(k+1)*t) < Real.exp (-k*t) := Real.exp_lt_exp.mpr (by linarith)
  exact ⟨by nlinarith,by nlinarith⟩

theorem solution_no_argmax (L : ℝ → ℝ) (k : ℝ) (hk : 0 < k)
    (hn : ∀ r : ℝ, 0 ≤ L r) :
    ¬ ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → score (L t) k t ≤ score (L r) k r := by
  rintro ⟨r,_,hr⟩
  obtain ⟨t,ht,h⟩ := solution_unbounded L k hk hn (score (L r) k r)
  exact (hr t ht).not_gt h

-- With all progenitors strictly subcritical, a triangular cascade of
-- incoming transitions can be controlled using a weighted population.
theorem solution_weighted (a b c x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hne : 0 < x+y) :
    ((c+1)/a)*(-a*x) + (c*x-b*y) < 0 := by
  have e : (c+1)/a*a = c+1 := div_mul_cancel₀ _ ha.ne'
  rcases eq_or_lt_of_le hy with h|h
  · nlinarith [congrArg (fun z : ℝ => z*x) e]
  · nlinarith [congrArg (fun z : ℝ => z*x) e, mul_pos hb h]

end
end BioProblems.Proofs.ProgenitorLikelihood
