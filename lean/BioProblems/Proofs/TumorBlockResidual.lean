import BioProblems.Statements.TumorBlockResidual

namespace BioProblems.Proofs.TumorBlockResidual

/- PMC8277490 · Model architecture, Eqs. (1)–(2), subdomain conditions, Table 1, Figs. 4–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8277490/ -/
open BioProblems.Statements.TumorBlockResidual

theorem solution_gap (n m r s : ℝ) (h : 0 < n+m) :
    (n+m)*(res n m r s-r)=m*(s-r) := by
  unfold res
  field_simp
  ring

theorem solution_direction (n m r s : ℝ) (hn : 0 < n) (hm : 0 < m) :
    res n m r s < r ↔ s < r := by
  unfold res
  rw [div_lt_iff₀ (add_pos hn hm)]
  constructor
  · intro h
    by_contra! hh
    linarith [mul_le_mul_of_nonneg_left hh hm.le]
  · intro h
    linarith [mul_lt_mul_of_pos_left h hm]

theorem solution_direction_counter :
    res 1 3 4 0 < 4 ∧ 1 < res 1 1 1 9 ∧ res 2 2 1 1=1 := by norm_num [res]

theorem solution_peak (n x r : ℝ) (hn : 0 < n) (h : x^2 ≤ n*r) :
    x^2/n ≤ r := (div_le_iff₀ hn).mpr (by linarith)

theorem solution_overlap :
    let a : Finset ℕ := {0,1}
    let b : Finset ℕ := {1,2}
    let c : Finset ℕ := {2}
    a ∩ b ∩ c = ∅ ∧ a ∩ b ≠ ∅ ∧ a ∪ b ∪ c = {0,1,2} := by decide

theorem solution_ownership {ι α : Type} (s : ι → Set α) (d : Set α)
    (hc : ∀ x ∈ d, ∃ i, x ∈ s i)
    (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) :
    ∀ x ∈ d, ∃! i, x ∈ s i := by
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra hn
  exact Set.disjoint_left.mp (hd j i hn) hj hi

theorem solution_halo (n : ℕ) : (n+2)^3-n^3=6*n^2+12*n+8 := by
  have h : (n+2)^3=6*n^2+12*n+8+n^3 := by ring
  rw [h, Nat.add_sub_cancel]

theorem solution_sizes :
    64*(64:ℕ)^3=256^3 ∧ 64*(128:ℕ)^3=512^3 ∧
    256*(50:ℝ)/1000=64/5 ∧ 512*(50:ℝ)/1000=128/5 := by norm_num

theorem solution_graph_step (x d : Fin 3 → ℤ) (h : d ≠ 0) :
    ∑ i, d i*x i < ∑ i, d i*(x i+d i) := by
  obtain ⟨j,hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra! he
    exact h (funext he)
  exact Finset.sum_lt_sum (fun i _ => by nlinarith [sq_nonneg (d i)])
    ⟨j, Finset.mem_univ _, by nlinarith [sq_pos_of_ne_zero hj]⟩

end BioProblems.Proofs.TumorBlockResidual
