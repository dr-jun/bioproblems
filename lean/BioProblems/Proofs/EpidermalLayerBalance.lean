import BioProblems.Statements.EpidermalLayerBalance
open BioProblems.Statements.EpidermalLayerBalance

namespace BioProblems.Proofs.EpidermalLayerBalance

/- PMC5843350 · Cell lineage model, Eqs. 1–3 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5843350/ -/
theorem solution_layers (p q a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) :
    balanced p q a b c d ↔
      p=1/2 ∧ q<1/2 ∧ a=(1-2*q)*b ∧ c=a+b ∧ d=c := by
  constructor
  · rintro ⟨e,f,g,h⟩
    have j := (mul_eq_zero.mp e).resolve_right ha.ne'
    have k : p=1/2 := by linarith
    rw [k] at f
    refine ⟨k,?_,by linarith,by linarith,h.symm⟩
    by_contra! u
    nlinarith [mul_nonneg (show 0 ≤ 2*q-1 by linarith) hb]
  · rintro ⟨rfl,_,rfl,rfl,rfl⟩
    exact ⟨by ring,by ring,by ring,rfl⟩

theorem solution_empty (p q b c d : ℝ) :
    balanced p q 0 b c d ↔ (b=0 ∨ q=1/2) ∧ c=b ∧ d=b := by
  constructor
  · rintro ⟨_,e,g,h⟩
    have f : (2*q-1)*b=0 := by linarith
    exact ⟨(mul_eq_zero.mp f).elim (fun u => Or.inr (by linarith)) Or.inl,
      by linarith,by linarith⟩
  · rintro ⟨h,rfl,rfl⟩
    rcases h with rfl|rfl <;> norm_num [balanced]

end BioProblems.Proofs.EpidermalLayerBalance
