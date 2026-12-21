import BioProblems.Statements.HeartTumourTiming
open BioProblems.Statements.HeartTumourTiming

namespace BioProblems.Proofs.HeartTumourTiming

/- Two-Compartment Heart-Tumour Model (8)–(14), dosing schedule (15)–(21), three therapy scenarios
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12339619.1/PMC12339619.1.xml -/

theorem solution_global_schedule {n : ℕ} (J : (Fin n → ℝ) → ℝ) (a b : Fin n → ℝ)
    (hab : a ≤ b) (h : ContinuousOn J (Set.Icc a b)) :
    ∃ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, J u ≤ J v := by
  obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab) h
  exact ⟨u,hu,fun _ hv => hmin hv⟩

theorem solution_grid_bound (best grid near K h : ℝ)
    (h0 : best ≤ grid) (h1 : grid ≤ near) (h2 : |near-best| ≤ K*h) :
    0 ≤ grid-best ∧ grid-best ≤ K*h := by
  have p := (abs_le.mp h2).2
  constructor <;> linarith

theorem solution_tumour_sign (r T a K : ℝ) (hr : 0<r) (ht : 0<T) (ha : 0<a) (hk : T<K) :
    0<r*T*(T/a-1)*(1-T/K) ↔ a<T := by
  have h : 0 < K := ht.trans hk
  have v : 0 < 1-T/K := sub_pos.mpr ((div_lt_one h).mpr hk)
  rw [mul_pos_iff_of_pos_right v,mul_pos_iff_of_pos_left (by positivity),sub_pos,one_lt_div ha]

end BioProblems.Proofs.HeartTumourTiming
