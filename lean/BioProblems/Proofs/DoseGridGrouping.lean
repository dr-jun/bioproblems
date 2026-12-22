import BioProblems.Statements.DoseGridGrouping
open BioProblems.Statements.DoseGridGrouping

namespace BioProblems.Proofs.DoseGridGrouping

/- PMC12706421 · Fig. 2, meaningful partitions, Eqs. (1)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12706421/ -/
theorem solution_prefix (s t : Set (ℕ × ℕ)) (hs : Down s) :
    Down (s ∪ t) ↔ ∀ x ∈ t, ∀ y, y ≤ x → y ∉ s → y ∈ t := by
  constructor
  · intro h x hx y hy hn
    exact (h x (.inr hx) y hy).resolve_left hn
  · intro h x hx y hy
    rcases hx with hx|hx
    · exact .inl (hs x hx y hy)
    · by_cases hn : y ∈ s
      · exact .inl hn
      · exact .inr (h x hx y hy hn)

theorem solution_pool (u v z : ℝ) (h : 0 < u+v) :
    (score u v z = 0 ↔ z = u/(u+v)) ∧
    (0 < score u v z ↔ z < u/(u+v)) := by
  unfold score
  rw [eq_div_iff h.ne', lt_div_iff₀ h]
  constructor <;> constructor <;> intro h' <;> linarith

theorem solution_edges (u : ℝ) (hu : 0 < u) :
    score u 0 1 = 0 ∧ score 0 u 0 = 0 ∧ ∀ z, 0 < z → z < 1 →
      score 0 u z < 0 ∧ 0 < score u 0 z := by
  unfold score
  refine ⟨by ring, by ring, ?_⟩
  intro z hz hz'
  constructor <;> nlinarith

theorem solution_relabel (f : ℕ → ℝ) (i j : ℕ) (r : ℝ) :
    r + f i + f j = r + f j + f i := by ring

theorem solution_downward_witness (s : Set (ℕ × ℕ)) (hs : Down s) (h : (3,2) ∈ s) :
    (3,1) ∈ s ∧ (2,2) ∈ s :=
  ⟨hs _ h _ (by decide), hs _ h _ (by decide)⟩

end BioProblems.Proofs.DoseGridGrouping
