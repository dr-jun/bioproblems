import BioProblems.Statements.ParticleSurvivalPooling
open BioProblems.Statements.ParticleSurvivalPooling

namespace BioProblems.Proofs.ParticleSurvivalPooling

/- PMC6615091 · Clonogenic survival assays, Results on survival and double-strand break repair · https://pmc.ncbi.nlm.nih.gov/articles/PMC6615091/ -/
theorem solution_normalization (t p c q : ℝ) (hp : 0 < p) (hc : 0 < c) (hq : 0 < q) :
    sf t p c q = t*q/(p*c) ∧ (sf t p c q ≤ 1 ↔ t*q ≤ p*c) := by
  have h : sf t p c q = t*q/(p*c) := by unfold sf; field_simp
  exact ⟨h,by rw [h,div_le_iff₀ (by positivity : 0 < p*c),one_mul]⟩

theorem solution_pool (x y z a b c : ℝ) (h : 0 < a+b+c) :
    (a*x+b*y+c*z)/(a+b+c) ≤ (x+y+z)/3 ↔
    (a-b)*(x-y)+(a-c)*(x-z)+(b-c)*(y-z) ≤ 0 := by
  rw [div_le_div_iff₀ h (by norm_num : (0:ℝ)<3)]
  constructor <;> intro h1 <;> nlinarith

theorem solution_reversal :
    (sf 5 200 5 200+sf 45 200 180 200+sf 45 200 180 200)/3 > 2/5 ∧
    sf 95 600 365 600 < 2/5 ∧ sf 2 200 5 200 = 2/5 ∧ sf 72 200 180 200 = 2/5 := by
  norm_num [sf]

theorem solution_rate_alias (a b T : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    ∃ f g : ℝ → ℝ, f 0 = g 0 ∧ f T = g T ∧ f (T/2) ≠ g (T/2) ∧
      ∀ t, 0 ≤ t → t ≤ T → 0 < f t ∧ 0 < g t := by
  let f := fun t : ℝ => a*(T-t)+b*t
  let g := fun t : ℝ => f t + t*(T-t)
  refine ⟨f,g,by simp [g],by simp [g],?_,?_⟩
  · have h : 0 < T/2*(T-T/2) := mul_pos (by linarith) (by linarith)
    exact ne_of_lt (lt_add_of_pos_right _ h)
  · intro t l u
    have hu := sub_nonneg.mpr u
    have h : 0 < f t := by
      dsimp [f]
      rcases lt_or_eq_of_le l with hh|hh
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hu) (mul_pos hb hh)
      · rw [← hh]; simpa using mul_pos ha ht
    exact ⟨h,add_pos_of_pos_of_nonneg h (mul_nonneg l hu)⟩

end BioProblems.Proofs.ParticleSurvivalPooling
