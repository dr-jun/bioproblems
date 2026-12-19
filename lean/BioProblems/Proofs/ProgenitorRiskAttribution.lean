import BioProblems.Statements.ProgenitorRiskAttribution

open BioProblems.Statements.ProgenitorRiskAttribution

/- Mathematical model, FD1–FD3 and parity simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5477484.1/PMC5477484.1.xml -/
namespace BioProblems.Proofs.ProgenitorRiskAttribution
noncomputable section

theorem solution_validity (g z n : ℝ) (hg : 0<g) (h₁ : g≤1) (hz : 0<z) (hn : 0≤n) :
    (∀ i : ℝ, 0 ≤ i → i ≤ z+n → renewal g z i ∈ Set.Icc (0:ℝ) 1) ↔ n ≤ z := by
  constructor
  · intro h
    have he := (h (z+n) (by linarith) le_rfl).1
    unfold renewal at he
    have hw := (div_le_iff₀ (by positivity : 0<2*z)).mp (sub_nonneg.mp he)
    nlinarith
  · intro h i hi hj
    unfold renewal
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity : 0<2*z)]
      nlinarith
    · exact le_trans (sub_le_self _ (by positivity)) h₁
theorem solution_geo (n : ℕ) :
    ∑ i ∈ Finset.range (n+1), (2:ℝ)^i = 2^(n+1)-1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,pow_succ _ (n+1)]
    ring
theorem solution_attribution (p a : ℝ) (hp : p<1) (h : a ≤ p) :
    ∃ b ∈ Set.Icc (0:ℝ) 1, combine a b=p := by
  have h₁ : 0<1-a := by linarith
  refine ⟨(p-a)/(1-a), ⟨div_nonneg (by linarith) h₁.le, (div_le_iff₀ h₁).mpr (by linarith)⟩, ?_⟩
  unfold combine
  rw [mul_div_cancel₀ _ h₁.ne']
  ring
theorem solution_bound (a b : ℝ) (ha : a≤1) (hb : 0 ≤ b) : a ≤ combine a b := by
  unfold combine
  nlinarith
theorem solution_moran (x y w : ℝ) (hx : 0<x) (hy : 0<y) (hw : 0<w) :
    w*x/(w*x+y)*(y/(x+y))= w*(y/(w*x+y)*(x/(x+y))) := by
  field_simp

end
end BioProblems.Proofs.ProgenitorRiskAttribution
