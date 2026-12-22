import BioProblems.Statements.TorsadePanelScore

noncomputable section
namespace BioProblems.Proofs.TorsadePanelScore
open BioProblems.Statements.TorsadePanelScore

theorem solution_normalize (n a b c d : ℝ) :
    (a+b/10+c/30+d/100)/(n*(1+1/10+1/30+1/100)) = score n a b c d := by
  unfold score
  by_cases h : n = 0
  · simp [h]
  field_simp
  ring

theorem solution_range (n a b c d : ℝ) (hn : 0 < n) (ha : a ∈ Set.Icc 0 n)
    (hb : b ∈ Set.Icc 0 n) (hc : c ∈ Set.Icc 0 n) (hd : d ∈ Set.Icc 0 n) :
    score n a b c d ∈ Set.Icc 0 1 ∧
    (score n a b c d = 0 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∧
    (score n a b c d = 1 ↔ a=n ∧ b=n ∧ c=n ∧ d=n) := by
  have hp : 0 < 343*n := by positivity
  rcases ha with ⟨ha,ha'⟩
  rcases hb with ⟨hb,hb'⟩
  rcases hc with ⟨hc,hc'⟩
  rcases hd with ⟨hd,hd'⟩
  simp only [score, Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp, div_eq_iff hp.ne']
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; ring
  · intro h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩; ring

theorem solution_extension (n a b c d : ℝ) (hn : 0<n) :
    score n a b c d - (300*a+30*b+10*c)/(340*n) =
    3/343*(d/n-(300*a+30*b+10*c)/(340*n)) := by
  unfold score
  field_simp
  ring

theorem solution_nonidentification (n : ℝ) :
    score n 1 0 0 0 = score n 0 10 0 0 := by norm_num [score]

end BioProblems.Proofs.TorsadePanelScore
