import BioProblems.Statements.LeukemiaSchedule
open BioProblems.Statements.LeukemiaSchedule

namespace BioProblems.Proofs.LeukemiaSchedule

/- Hierarchical ODE, OTP, toxicity modeling, Appendix toxlin and odelin · https://arxiv.org/abs/1604.04913 -/
theorem solution_wrong_credit :
    anc 1300 2000 350 3000 false < 1000 ∧
    1000 ≤ min (1300+2000-350 : ℝ) 3000 ∧
    (∑ _l : Fin 4, ∑ _i : Fin 2, (1 : ℕ)) ≠
      (∑ _l : Fin 4, ∑ i : Fin 2, if i = 0 then (1 : ℕ) else 2) := by
  norm_num [anc, Fin.sum_univ_two, Fin.sum_univ_four]

theorem solution_correct (x b d cap : ℝ) (r : Bool) :
    anc x b d cap r = min (x+b-(if r then 0 else b+d)) cap := by
  cases r <;> simp [anc]
  ring_nf

theorem solution_threshold (x b d cap floor : ℝ) (h : floor ≤ cap) :
    floor ≤ anc x b d cap false ↔ floor+d ≤ x := by
  simp [anc, h, ← sub_eq_add_neg, le_sub_iff_add_le]

theorem solution_choose {A B : Type} (admit : A → Prop) (ok : A → B → Prop)
    (cost : A → B → ℝ) (a : A) (b : B)
    (ha : admit a) (hb : ok a b)
    (localMin : ∀ v, ok a v → cost a b ≤ cost a v)
    (step : ∀ u, admit u → ∀ v, ok u v → ∃ w, ok a w ∧ cost a w ≤ cost u v) :
    admit a ∧ ok a b ∧ ∀ u, admit u → ∀ v, ok u v → cost a b ≤ cost u v := by
  refine ⟨ha, hb, ?_⟩
  intro u hu v hv
  obtain ⟨w, hw, h⟩ := step u hu v hv
  exact le_trans (localMin w hw) h

end BioProblems.Proofs.LeukemiaSchedule
