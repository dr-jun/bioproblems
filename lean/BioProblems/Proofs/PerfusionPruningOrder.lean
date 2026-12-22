import BioProblems.Statements.PerfusionPruningOrder
open BioProblems.Statements.PerfusionPruningOrder

namespace BioProblems.Proofs.PerfusionPruningOrder

/- PMC10903964 · Eqs. (1)–(3), (6)–(10), (16), (20), Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10903964/ -/
theorem solution_net (f n r d g l : ℝ) (hn : 0 < n) (hr : r < n) :
    frac f n < frac (f-d+g-l) (n-r) ↔ n*(d+l-g) < r*f := by
  unfold frac
  rw [div_lt_div_iff₀ hn (sub_pos.mpr hr)]
  constructor <;> intro h <;> linarith

theorem solution_optimizer {ι : Type} [Fintype ι] [Nonempty ι]
    (f n : ι → ℝ) (hn : ∀ i, 0 < n i) :
    ∃ i, ∀ j, f j * n i ≤ f i * n j := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => frac (f j) (n j)) Finset.univ_nonempty
  exact ⟨i,fun j => (div_le_div_iff₀ (hn j) (hn i)).mp (hi j (Finset.mem_univ j))⟩

theorem solution_all_ties {ι : Type} (f n : ι → ℝ) (hn : ∀ i, 0 < n i) (i : ι) :
    (∀ j, frac (f j) (n j) ≤ frac (f i) (n i)) ↔
    (∀ j, f j * n i ≤ f i * n j) := by
  exact forall_congr' fun j => div_le_div_iff₀ (hn j) (hn i)

theorem solution_disconnect (c v e : ℝ) (he : 1 < e) :
    frac (c+1-v+(e-1)) (e-1) - frac (c-v+e) e =
    (c-v+e)/(e*(e-1)) := by
  unfold frac
  have h : 0 < e := by linarith
  have hj : 0 < e-1 := by linarith
  field_simp
  ring

end BioProblems.Proofs.PerfusionPruningOrder
