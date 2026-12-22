import BioProblems.Statements.StatinModeContrasts
open BioProblems.Statements.StatinModeContrasts

namespace BioProblems.Proofs.StatinModeContrasts

/- PMC13532064 · Boolean logic model, gene assignment, Table 1 and Fig. 2A · https://pmc.ncbi.nlm.nih.gov/articles/PMC13532064/ -/
theorem solution_identification (x y : Fin 4 → ℤ)
    (mx : mixed x) (byv : ∀ i, y i=0 ∨ y i=1)
    (eq : ∀ i j, i < j → template x i j = template y i j) : x=y := by
  have delta (i j : Fin 4) : x j-x i = y j-y i := by
    rcases lt_trichotomy i j with e|e|e
    · exact eq i j e
    · simp [e]
    · have h := eq j i e
      unfold template at h
      omega
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := mx
  have h1 := delta u v
  have h2 := byv u
  have h3 := byv v
  funext i
  have h4 := delta u i
  omega

theorem solution_ambiguity : template (fun _ => 0) = template (fun _ => 1) := by
  funext i j
  simp [template]

theorem solution_missing (a b : Fin 4 → ℤ) (x : Fin 4)
    (h : ∀ i, i ≠ x → a i = b i) (g : a x ≠ b x) :
    a ≠ b ∧ ∀ i j, i ≠ x → j ≠ x → template a i j = template b i j := by
  refine ⟨fun e => g (congrFun e x),?_⟩
  intro i j hi hj
  rw [template,template,h _ hi,h _ hj]

theorem solution_count : Fintype.card (Fin 4 → Bool) - 2 = 14 := by simp

end BioProblems.Proofs.StatinModeContrasts
