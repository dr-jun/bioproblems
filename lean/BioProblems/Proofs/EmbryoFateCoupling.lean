import BioProblems.Statements.EmbryoFateCoupling
open BioProblems.Statements.EmbryoFateCoupling

namespace BioProblems.Proofs.EmbryoFateCoupling

/- PMC12327801, Eqs 1–3, Figs 3–4, synthetic embryos and fusion · https://doi.org/10.1242/dev.204717 -/
theorem solution_counter :
    mismatch (32/100) ≠ 64/100 ∧ mismatch (32/100)=272/625 := by norm_num [mismatch]
theorem solution_maximum (p : ℝ) : mismatch p ≤ 1/2 := by
  unfold mismatch
  nlinarith [sq_nonneg (p-1/2)]
theorem solution_coupling (p q : ℝ) (h : 0≤q) (k : q≤p) :
    0≤2*(p-q) ∧ 2*(p-q)≤2*p ∧ (2*(p-q)=2*p ↔ q=0) := by
  refine ⟨by linarith,by linarith,?_⟩
  constructor <;> intro e <;> linarith
theorem solution_fusion (a b t : ℝ) :
    (0≤t ∧ 0≤a-t ∧ 0≤b-t ∧ 0≤1-a-b+t) ↔
    max 0 (a+b-1) ≤ t ∧ t ≤ min a b := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.EmbryoFateCoupling
