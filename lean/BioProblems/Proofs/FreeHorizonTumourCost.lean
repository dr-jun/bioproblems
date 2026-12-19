import BioProblems.Statements.FreeHorizonTumourCost

open BioProblems.Statements.FreeHorizonTumourCost

/- OCProblem, Assumptions A1–A4 and regularityU, time derivative theorem, FONC:u and FONC:tau
   https://arxiv.org/src/1608.00488 -/
namespace BioProblems.Proofs.FreeHorizonTumourCost
noncomputable section

theorem solution_window (G : ℝ → ℝ) (r t a b : ℝ)
    (ha : HasDerivAt G a t) (hb : HasDerivAt G b (t-r)) :
    HasDerivAt (window G r) (a-b) t := by
  have H := hb.comp t ((hasDerivAt_id' t).sub_const r)
  have H2 := ha.sub H
  rw [mul_one] at H2
  exact H2

theorem solution_fixed_cost (C : ℝ) (G : ℝ → ℝ) (t v : ℝ) (h : HasDerivAt G v t) :
    HasDerivAt (fun s => C+G s) v t := by
  exact h.const_add C

theorem solution_misprint (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1/2+s) 1 t ∧ (1:ℝ)≠1+1/2 := by
  refine ⟨?_,by norm_num⟩
  exact (hasDerivAt_id' t).const_add (1/2)

theorem solution_box (x : ℝ) : 0 ≤ clipDose x ∧ clipDose x ≤ 1 ∧
    ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ (clipDose x-x)*(v-clipDose x) := by
  unfold clipDose
  refine ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _),?_⟩
  intro v hv
  by_cases h : x ≤ 0
  · rw [min_eq_right (by linarith : x ≤ 1),max_eq_left h]
    exact mul_nonneg (by linarith) (by linarith [hv.1])
  by_cases k : 1 ≤ x
  · rw [min_eq_left k,max_eq_right zero_le_one]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [hv.2])
  rw [min_eq_right (by linarith : x ≤ 1),max_eq_right (by linarith : 0 ≤ x)]
  simp

theorem solution_unique (u x : ℝ) (hu : u∈Set.Icc (0:ℝ) 1)
    (h : ∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ (u-x)*(v-u)) : u=clipDose x := by
  obtain ⟨a,b,hc⟩ := solution_box x
  nlinarith [hc u hu,h (clipDose x) ⟨a,b⟩]

theorem solution_timecone (t T v : ℝ) (h : ∀ y ∈ Set.Icc (0:ℝ) T, 0 ≤ v*(y-t))
    (ht : 0<t) (hT : t<T) : v=0 := by
  have h0 := h 0 ⟨le_rfl,by linarith⟩
  have h1 := h T ⟨by linarith,le_rfl⟩
  rcases lt_trichotomy v 0 with hv|hv|hv
  · exact False.elim ((not_lt.mpr h1) (mul_neg_of_neg_of_pos hv (by linarith)))
  · exact hv
  · exact False.elim ((not_lt.mpr h0) (mul_neg_of_pos_of_neg hv (by linarith)))

theorem solution_open_time_failure (T : ℝ) (t c : ℝ)
    (ht : t ∈ Set.Ioo (0:ℝ) T) (hc : 0 ≤ c) :
    ∃ s ∈ Set.Ioo (0:ℝ) T, s < c+t := by
  exact ⟨t/2,⟨by linarith [ht.1],by linarith [ht.1,ht.2]⟩,by linarith [ht.1]⟩

theorem solution_closed_time (T : ℝ) (hT : 0<T) (v : ℝ) :
    ((∀ y ∈ Set.Icc (0:ℝ) T, 0 ≤ v*(y-0)) ↔ 0 ≤ v) ∧
    ((∀ y ∈ Set.Icc (0:ℝ) T, 0 ≤ v*(y-T)) ↔ v ≤ 0) := by
  constructor
  · constructor
    · intro h
      exact nonneg_of_mul_nonneg_left (h T ⟨hT.le,le_rfl⟩) (by linarith)
    · intro h y hy
      exact mul_nonneg h (by linarith [hy.1])
  · constructor
    · intro h
      by_contra! hv
      exact (not_lt.mpr (h 0 ⟨le_rfl,hT.le⟩)) (mul_neg_of_pos_of_neg hv (by linarith))
    · intro h y hy
      exact mul_nonneg_of_nonpos_of_nonpos h (by linarith [hy.2])

end
end BioProblems.Proofs.FreeHorizonTumourCost
