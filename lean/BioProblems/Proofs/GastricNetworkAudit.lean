import BioProblems.Statements.GastricNetworkAudit
open BioProblems.Statements.GastricNetworkAudit

namespace BioProblems.Proofs.GastricNetworkAudit

/- PMC4567168, Figs. 3–4, S3 Dataset pcbi.1004426.s004.zginml, logical model simulation and growth definition · https://pmc.ncbi.nlm.nih.gov/articles/PMC4567168/ -/
theorem solution_strict (x y z : ℤ) : strongPair x y z ↔ z<x ∧ z<y := lt_min_iff

theorem solution_equal (x y : ℤ) : ¬strongPair x y (min x y) := lt_irrefl _

theorem solution_single_sink {α : Type} (R : α → α → Prop) (h : ∀ x, R x x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (v : α) (reach : ∀ x, R x v) (x : α) (hx : R v x) :
    (∀ y, R x y → R y x) ∧ (∀ y, R y y → R y x) := by
  have hr : ∀ y, R y x := fun y => tr y v x (reach y) hx
  exact ⟨fun y _ => hr y,fun y _ => tr y y x (h y) (hr y)⟩

theorem solution_mean (a b c n p q : ℝ) (hn : 0<n) (hp : 0<p) (hq : 0<q) :
    c/q < min (a/n) (b/p) ↔ c*n < a*q ∧ c*p < b*q := by
  rw [lt_min_iff,div_lt_div_iff₀ hq hn,div_lt_div_iff₀ hq hp]

theorem solution_table :
    List.filter (fun z : ℤ × ℤ × ℤ => decide (z.2.2 < min z.1 z.2.1))
      [(3,6,3),(3,6,2),(3,4,1),(3,2,1),(3,6,3),(3,-2,0),
       (6,6,6),(6,4,2),(6,2,0),(6,6,6),(6,-2,6),
       (6,4,4),(6,2,2),(6,6,6),(6,-2,-2),
       (4,2,2),(4,6,4),(4,-2,-2),(2,6,2),(2,-2,-2),(6,-2,-2)] =
       [(3,6,2),(3,4,1),(3,2,1),(6,4,2),(6,2,0)] := by decide

end BioProblems.Proofs.GastricNetworkAudit
