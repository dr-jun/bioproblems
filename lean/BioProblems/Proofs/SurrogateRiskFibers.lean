import BioProblems.Statements.SurrogateRiskFibers

namespace BioProblems.Proofs.SurrogateRiskFibers

/- PMC3597127 · §§2–3 Eqs. (4)–(9), Props. 1–3, Table 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3597127/ -/
open BioProblems.Statements.SurrogateRiskFibers

theorem solution_joint_range (m t a c b : ℝ) (h : feasible m t a c b) :
    max 0 (t-m+a) / a ≤ b/a ∧ b/a ≤ min a t / a := by
  rcases h with ⟨ha, _, _, _, hb, hba, hbt, hr⟩
  exact ⟨div_le_div_of_nonneg_right (max_le hb (by linarith)) ha.le,
    div_le_div_of_nonneg_right (le_min hba hbt) ha.le⟩

theorem solution_attainment (m t a c b : ℝ) (ha : 0 < a) (ham : a ≤ m)
    (hc : 0 ≤ c) (hca : c ≤ a) (hl : max 0 (t-m+a) ≤ b) (hu : b ≤ min a t) :
    feasible m t a c b := by
  rw [max_le_iff] at hl
  rw [le_min_iff] at hu
  exact ⟨ha,ham,hc,hca,hl.1,hu.1,hu.2,by linarith [hl.2]⟩

theorem solution_filled_table (a c b : ℝ) (_ha : 0 < a) (hc : 0 ≤ c) (hca : c ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ c ∧ x ≤ b ∧ c+b-x ≤ a := by
  refine ⟨max 0 (c+b-a), le_max_left _ _, max_le hc (by linarith),
    max_le hb (by linarith), ?_⟩
  linarith [le_max_right (0:ℝ) (c+b-a)]

theorem solution_closeout (m c p : ℝ) (hm : 0 < m) :
    placeboRisk m c = p ↔ c = m*(1-p) := by
  rw [placeboRisk, div_eq_iff hm.ne']
  constructor <;> intro h <;> linarith

theorem solution_identified_contrast (m n c d : ℝ) (hm : 0 < m) (hn : 0 < n) :
    m * placeboRisk m c + n * placeboRisk n d = m+n-(c+d) := by
  unfold placeboRisk
  field_simp
  ring

theorem solution_no_named_coordinate :
    feasible 6 3 3 2 1 ∧ feasible 6 3 5 2 2 ∧ (3+5:ℝ)=5+3 ∧
    placeboRisk 3 2 ≠ placeboRisk 5 2 ∧ (1:ℝ)/3 ≠ 2/5 := by
  norm_num [placeboRisk, feasible]

theorem solution_equal_early (m t c b : ℝ) (h : feasible m t m c b) :
    b = t ∧ placeboRisk m c = 1-c/m := by
  have hm := h.1
  unfold feasible at h
  obtain ⟨_,_,_,_,_,_,h₁,h₂⟩ := h
  exact ⟨by linarith, by unfold placeboRisk; field_simp⟩

end BioProblems.Proofs.SurrogateRiskFibers
