import BioProblems.Statements.GataFiveEquilibria

open BioProblems.Statements.GataFiveEquilibria

namespace BioProblems.Proofs.GataFiveEquilibria

noncomputable section

theorem solution_classification : TargetClassification := by
  constructor
  · norm_num [points, Finset.card_insert_of_notMem]
  intro x y z hx hy hz
  simp only [points, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    rw [sub_eq_zero, div_eq_iff (by positivity)] at h₁ h₂ h₃
    have fy : y = 0 ∨ 1+x+y+z+y*z = 6 := by
      apply or_iff_not_imp_left.mpr
      intro hn
      apply mul_left_cancel₀ hn
      linarith
    have fz : z = 0 ∨ 1+2*x+y+z+x*z+y*z = 5 := by
      apply or_iff_not_imp_left.mpr
      intro hn
      apply mul_left_cancel₀ hn
      linarith
    rcases fy with rfl | fy
    · rw [mul_zero, add_zero, add_zero] at h₁
      have fx : x = 0 ∨ 1+x+z+x*z = 4 := by
        apply or_iff_not_imp_left.mpr
        intro hn
        apply mul_left_cancel₀ hn
        linarith
      rcases fx with rfl | fx
      · rcases fz with rfl | fz
        · simp
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
      · rcases fz with rfl | fz
        · exact Or.inr (Or.inl ⟨by linarith, rfl, rfl⟩)
        · have hx1 : x = 1 := by linarith
          subst x
          have hz1 : z = 1 := by linarith
          simp [hz1]
    · rcases fz with rfl | fz
      · have hx4 : x = 4 := by
          have hsum : 1+x+y+0+x*0 = 6 := by linarith
          rw [hsum] at h₁
          linarith
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx4, by linarith, rfl⟩)))
      · nlinarith [mul_nonneg hx hz]
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;>
      norm_num [stationary]

theorem solution_parameter_checks :
    (44:ℝ) > 4*1 ∧ (6:ℝ) > 1*1 ∧ (11:ℝ) > 1*1 ∧
    (6:ℝ) < 1*(1+1*10) ∧ (11:ℝ) < 1*(1+6*10) ∧
    (44:ℝ) < 4*(1+6*10) ∧ (6:ℝ) < 1*(1+1*10) := by norm_num

private theorem interior : ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ balanced x y z := by
  let f : ℝ → ℝ := fun z => 369*z^2 + 345*z - 710
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc (show (1:ℝ)/2 ≤ 1 by norm_num)
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (1/2)) (f 1) by norm_num [Set.mem_Icc,f])
  change 369*z^2 + 345*z - 710 = 0 at he
  have hp : 0 < z := by linarith [hz.1]
  let x := 5/(5+3*z)
  let y := (5-z-x)/(1+3*z)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x < 1 := (div_lt_iff₀ (by positivity : 0 < 5+3*z)).mpr (by linarith)
  have hy : 0 < y := div_pos (by linarith [hz.2]) (by positivity)
  have h₁ : x*(5+3*z) = 5 := div_mul_cancel₀ _ (by positivity)
  have h₂ : y*(1+3*z) = 5-z-x := div_mul_cancel₀ _ (by positivity)
  refine ⟨x,y,z,hx,hy,hp,?_,?_,?_⟩
  · rw [sub_eq_zero, div_eq_iff (by positivity)]
    unfold y x
    field_simp
    ring_nf
    grind
  · rw [sub_eq_zero, div_eq_iff (by positivity)]
    linear_combination -y*h₂
  · rw [sub_eq_zero, div_eq_iff (by positivity)]
    linear_combination -z*h₂ - z*h₁

theorem solution_seven : TargetSeven := by
  obtain ⟨x,y,z,hx,hy,hz,hs⟩ := interior
  have hn : (x,y,z) ∉ boundaryPts := by
    simp [boundaryPts, hx.ne', hy.ne', hz.ne']
  refine ⟨insert (x,y,z) boundaryPts, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hn]
    norm_num [boundaryPts, Finset.card_insert_of_notMem]
  · intro p h
    simp only [boundaryPts, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hx.le,hy.le,hz.le,hs⟩
    all_goals norm_num [balanced]

end

end BioProblems.Proofs.GataFiveEquilibria
