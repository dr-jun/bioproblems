import BioProblems.Statements.TumorRowConflict
open BioProblems.Statements.TumorRowConflict

namespace BioProblems.Proofs.TumorRowConflict

/- Minimum Conflict-Free Row Split, Theorem thm:hard · https://arxiv.org/abs/1506.07675 -/
theorem solution_laminar {I : Type} (a b : I → Prop) : Compatible a b ↔
    (∀ x, a x → ¬ b x) ∨ (∀ x, a x → b x) ∨ (∀ x, b x → a x) := by
  classical
  unfold Compatible
  constructor
  · intro h
    by_contra h'
    push Not at h'
    obtain ⟨⟨x, ax, bx⟩, ⟨y, ay, by'⟩, ⟨z, bz, az⟩⟩ := h'
    exact h ⟨x,y,z,ax,bx,ay,by',az,bz⟩
  · rintro (h | h | h) ⟨x,y,z,ax,bx,ay,ny,nz,bz⟩
    · exact h x ax bx
    · exact ny (h y ay)
    · exact nz (h z bz)

theorem solution_edge_color {I : Type} (edge color : I → Prop)
    (h : Compatible edge color) (x marker : I)
    (hx : edge x) (hc : color x) (hm : color marker) (hn : ¬ edge marker) :
    ∀ y, edge y → color y := by
  intro y hy
  by_contra hny
  exact h ⟨x,y,marker,hx,hc,hy,hny,hn,hm⟩

theorem solution_budget {V : Type} [Fintype V] (n : V → ℕ)
    (h : ∀ v, 3 ≤ n v) (cap : (∑ v, n v) ≤ 3 * Fintype.card V) :
    ∀ v, n v = 3 := by
  intro v
  by_contra bad
  have lt : (∑ _ : V, (3:ℕ)) < ∑ i, n i :=
    Finset.sum_lt_sum (fun i _ => h i) ⟨v, Finset.mem_univ v, lt_of_le_of_ne (h v) (Ne.symm bad)⟩
  simp at lt
  omega

end BioProblems.Proofs.TumorRowConflict
