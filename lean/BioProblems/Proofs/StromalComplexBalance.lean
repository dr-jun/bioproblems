import BioProblems.Statements.StromalComplexBalance
open BioProblems.Statements.StromalComplexBalance

/- Reactions (1)–(4), kinetic equations (5)–(14), conservation laws, steady reduction and tissue equations (15)–(24).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6421845.1/PMC6421845.1.xml -/
namespace BioProblems.Proofs.StromalComplexBalance
noncomputable section

theorem solution_duplicate_rhs :
    PairFlux 1 1 1 0 0 ≠ PairFlux 1 1 1 0 1 := by norm_num [PairFlux]

theorem solution_repaired_pools (u v w b c h t a f r : ℝ) :
    (-u+v-b+h) + (w-h-c) + (u-v-w) + b+c = 0 ∧
    (-t+a+r) + (t-a-f) + (f-b-c-r) + b+c = 0 := by
  constructor <;> ring

theorem solution_binding_unique {K x y s t u v : ℝ} (hk : 0 ≤ K)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : x = K*s*t) (hy : y = K*u*v)
    (h1 : x < y → u ≤ s ∧ v ≤ t) (h2 : y < x → s ≤ u ∧ t ≤ v) : x = y := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨h3,h4⟩ := h1 h
    exact False.elim (h.not_ge (hy.le.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left h3 hk) h4 hv (mul_nonneg hk hs)).trans hx.ge)))
  · exact h
  · obtain ⟨h3,h4⟩ := h2 h
    exact False.elim (h.not_ge (hx.le.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left h3 hk) h4 ht (mul_nonneg hk hu)).trans hy.ge)))

end
end BioProblems.Proofs.StromalComplexBalance
