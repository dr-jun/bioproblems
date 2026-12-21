import BioProblems.Statements.HypoxiaRedoxCompatibility
open BioProblems.Statements.HypoxiaRedoxCompatibility

namespace BioProblems.Proofs.HypoxiaRedoxCompatibility

/- PMC13024212, (3)–(7), (11)–(12), §6.5–6.6 (18)–(19)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13024212.1/PMC13024212.1.xml -/

theorem solution_all_hypoxia (J b α β : ℝ) (hb : 0 < b) :
    (∀ H : ℝ, H ∈ Set.Icc (0:ℝ) 1 → mismatch J b α β H = 0) ↔
    J = b ∧ α = β := by
  unfold mismatch
  constructor
  · intro h
    have e := h 0 (by simp)
    have f := h 1 (by simp)
    have he : J = b := by linarith
    rw [he] at f
    exact ⟨he, (mul_left_inj' hb.ne').mp (show α*b=β*b by linarith)⟩
  · rintro ⟨rfl,rfl⟩ H _
    ring

theorem solution_isolated_hypoxia (J b α β H : ℝ) (hn : α*J-β*b ≠ 0) :
    mismatch J b α β H = 0 ↔ H = (b-J)/(α*J-β*b) := by
  unfold mismatch
  rw [eq_div_iff hn]
  constructor <;> intro h <;> linarith

theorem solution_redox_curve (J b α β H k G : ℝ) (hk : 0 < k) (hg : 0 < G) :
    (∃ R : ℝ, (1+α*H)*J-k*G*R=0 ∧ (1+β*H)*b-k*G*R=0) ↔
    mismatch J b α β H = 0 := by
  unfold mismatch
  constructor
  · rintro ⟨R,h₁,h₂⟩
    linarith
  · intro h
    refine ⟨(1+β*H)*b/(k*G), ?_⟩
    rw [mul_div_cancel₀ _ (mul_pos hk hg).ne']
    exact ⟨h, sub_self _⟩

theorem solution_spectral_obstruction :
    (2:ℝ)-1/2-1/2-1 = 0 ∧
    ¬ ∃ G R : ℝ, (1:ℝ)/2-G*R=0 ∧ 1-G*R=0 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨G,R,h,g⟩
  linarith

end BioProblems.Proofs.HypoxiaRedoxCompatibility
