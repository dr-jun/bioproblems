import BioProblems.Statements.EpithelialAttractors
open BioProblems.Statements.EpithelialAttractors

namespace BioProblems.Proofs.EpithelialAttractors

/- PMC7041120, Eq. (2), Figs. 2–7, parameter graphs and EMT model · https://pmc.ncbi.nlm.nih.gov/articles/PMC7041120/ -/
theorem solution_cut_invariant {ι : Type} {F : (ι → ℕ) → ι → ℕ}
    (hm : Monotone F) {x y z : ι → ℕ} (hx : x ≤ F x) (hy : x ≤ y)
    (h : edge F y z) : x ≤ z := by
  obtain ⟨i,rest,move⟩ := h
  intro j
  by_cases e : j=i
  · subst j
    have h₁ : x i ≤ F y i := (hx.trans (hm hy)) i
    have h₂ : x i ≤ y i := hy i
    change x i ≤ z i
    rcases move with ⟨_,up⟩ | ⟨down,hdown⟩
    · rw [up]
      exact h₂.trans (Nat.le_succ _)
    · rw [← hdown] at down
      exact h₁.trans (Nat.le_of_lt_succ down)
  · rw [rest j e]
    exact hy j

theorem solution_strict_barrier {ι : Type} {F : (ι → ℕ) → ι → ℕ}
    (hm : Monotone F) {x y : ι → ℕ} (hx : x ≤ F x) (i : ι)
    (hi : x i < F x i) (hy : x ≤ y) (he : x i < y i) :
    ¬ Relation.ReflTransGen (edge F) y x := by
  have inv : ∀ z, Relation.ReflTransGen (edge F) y z → x ≤ z ∧ x i < z i := by
    intro z path
    induction path with
    | refl => exact ⟨hy,he⟩
    | @tail b c _ step ih =>
      refine ⟨solution_cut_invariant hm hx ih.1 step,?_⟩
      obtain ⟨j,rest,move⟩ := step
      by_cases e : i=j
      · subst j
        have h₁ : F x i ≤ F b i := hm ih.1 i
        have h₂ : x i < b i := ih.2
        rcases move with ⟨hh,he⟩ | ⟨hh,he⟩ <;> omega
      · rw [rest i e]
        exact ih.2
  intro path
  exact (lt_irrefl _) (inv x path).2

theorem solution_endpoint_pair {ι : Type} (F : (ι → ℕ) → ι → ℕ) (top : ι → ℕ)
    (i : ι) (ht : 0 < top i) (lo : F 0 = 0) (hi : F top = top) :
    ∃ x y, F x=x ∧ F y=y ∧ x≠y := by
  refine ⟨0,top,lo,hi,?_⟩
  intro he
  have h : 0 = top i := congrFun he i
  exact ht.ne h

theorem solution_Zeb_correct : (1:ℝ)-35280/56448 = 3/8 ∧
    (1:ℝ)-35280/56448 ≠ 48/100 := by norm_num

theorem solution_edge_misindex : (1:ℝ)*2*1 ≠ 1*3*1 := by norm_num
theorem solution_independent_edge (s o m m2 : ℝ) (hs : 0<s) (ho : 0<o) (hm : m < m2) :
    s*m*o < s*m2*o := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hm hs) ho

end BioProblems.Proofs.EpithelialAttractors
