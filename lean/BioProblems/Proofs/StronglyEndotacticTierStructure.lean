import BioProblems.Statements.StronglyEndotacticTierStructure

/-!
# Proofs for Tier Structure of Strongly Endotactic Reaction Networks

Complete machine-checked Lean 4 proofs for Anderson, Cappelletti, Kim, and Nguyen (2018),
arXiv:1808.05328.
-/

namespace BioProblems.StronglyEndotacticTierStructure

private lemma iprod_fin2 (w v : Fin 2 → ℝ) : iprod w v = w 0 * v 0 + w 1 * v 1 := by
  unfold iprod
  simp [Fin.sum_univ_two]

private lemma iprod_sub {d : ℕ} (w a b : Fin d → ℝ) :
    iprod w (fun i => a i - b i) = iprod w a - iprod w b := by
  unfold iprod
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => by ring)

theorem solution_example_SE_transient_sweep_test :
    StatementSETransientSweepTest := by
  intro w ⟨r0, hr0, hne0⟩
  have h00 : iprod w c00 = 0 := by rw [iprod_fin2]; simp [c00]
  have h21 : iprod w c21 = 2 * w 0 + w 1 := by rw [iprod_fin2]; simp [c21]; ring
  have h44 : iprod w c44 = 4 * w 0 + 4 * w 1 := by rw [iprod_fin2]; simp [c44]; ring
  have h10 : iprod w c10 = w 0 := by rw [iprod_fin2]; simp [c10]
  have hw_nz : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne0
    rw [iprod_fin2, h.1, h.2]
    ring
  constructor
  · intro r hr hmax
    have hle00 := hmax.2 (c00, c21) (by simp [netSETransient])
    have hle21 := hmax.2 (c21, c44) (by simp [netSETransient])
    have hle44 := hmax.2 (c44, c10) (by simp [netSETransient])
    simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [iprod_sub, h21, h00]; rw [h21, h00] at hle21; linarith
    · rw [iprod_sub, h44, h21]; rw [h44, h21] at hle44; linarith
    · rw [iprod_sub, h10, h44]
      rw [h00, h44] at hle00
      rw [h21, h44] at hle21
      linarith
  · by_cases hA : 0 ≤ 2 * w 0 + w 1 ∧ 0 ≤ 4 * w 0 + 4 * w 1
    · by_cases hB : 2 * w 0 + w 1 ≤ 4 * w 0 + 4 * w 1
      · refine ⟨(c44, c10), by simp [netSETransient], ?_, ?_⟩
        · refine ⟨⟨c10, by simp [netSETransient]⟩, ?_⟩
          intro r hr
          simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · rw [h00, h44]; linarith
          · rw [h21, h44]; linarith
          · exact le_rfl
        · rw [iprod_sub, h10, h44]
          by_contra hge
          push Not at hge
          have hw0 : w 0 = 0 := by linarith
          have hw1 : w 1 = 0 := by linarith
          rcases hw_nz with h0 | h1
          · exact h0 hw0
          · exact h1 hw1
      · refine ⟨(c21, c44), by simp [netSETransient], ?_, ?_⟩
        · refine ⟨⟨c44, by simp [netSETransient]⟩, ?_⟩
          intro r hr
          simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · rw [h00, h21]; linarith
          · exact le_rfl
          · rw [h44, h21]; linarith
        · rw [iprod_sub, h44, h21]; linarith
    · by_cases hC : 0 ≤ 2 * w 0 + w 1
      · have h44_neg : 4 * w 0 + 4 * w 1 < 0 := by
          by_contra h
          exact hA ⟨hC, not_lt.mp h⟩
        refine ⟨(c21, c44), by simp [netSETransient], ?_, ?_⟩
        · refine ⟨⟨c44, by simp [netSETransient]⟩, ?_⟩
          intro r hr
          simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · rw [h00, h21]; linarith
          · exact le_rfl
          · rw [h44, h21]; linarith
        · rw [iprod_sub, h44, h21]; linarith
      · by_cases hD : 0 ≤ 4 * w 0 + 4 * w 1
        · refine ⟨(c44, c10), by simp [netSETransient], ?_, ?_⟩
          · refine ⟨⟨c10, by simp [netSETransient]⟩, ?_⟩
            intro r hr
            simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · rw [h00, h44]; linarith
            · rw [h21, h44]; linarith
            · exact le_rfl
          · rw [iprod_sub, h10, h44]; linarith
        · refine ⟨(c00, c21), by simp [netSETransient], ?_, ?_⟩
          · refine ⟨⟨c21, by simp [netSETransient]⟩, ?_⟩
            intro r hr
            simp only [netSETransient, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · exact le_rfl
            · rw [h21, h00]; linarith
            · rw [h44, h00]; linarith
          · rw [iprod_sub, h21, h00]; linarith

theorem solution_tier_order_preorder_and_equivalence :
    StatementTierOrderProperties := by
  intro C rank
  refine ⟨fun _ => le_rfl, fun _ _ _ h1 h2 => le_trans h2 h1, fun y1 y2 => le_total (rank y2) (rank y1), ?_⟩
  exact ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun h => ⟨h.2, h.1⟩,
    fun h1 h2 => ⟨le_trans h2.1 h1.1, le_trans h1.2 h2.2⟩⟩

theorem solution_example_tier_sequences_proper_vs_transversal :
    StatementExampleTierSequences := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hn_pos)
  have hrt_ne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
  have hexp_ne : Real.exp (n : ℝ) ≠ 0 := ne_of_gt (Real.exp_pos _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
    · simp [seqProper, stoichV1, stoichV2, Nat.cast_add, Nat.cast_one]
      try ring
  · simp [seqProper, hsq]
    field_simp [ne_of_gt hn_pos]
  · simp [seqHat]
    field_simp [hexp_ne]
  · simp [seqHat]
    field_simp [hexp_ne, ne_of_gt hn_pos]

theorem solution_published_erratum_L450_normal_vector :
    StatementPublishedErratumL450 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · unfold iprod normalPrintedL450 stoichV1; simp [Fin.sum_univ_three]; norm_num
  · unfold iprod normalPrintedL450 stoichV2; simp [Fin.sum_univ_three]; norm_num
  · unfold iprod normalTrue stoichV1; simp [Fin.sum_univ_three]
  · unfold iprod normalTrue stoichV2; simp [Fin.sum_univ_three]
  · intro n hn
    have heq : iprod (fun i => seqHat (n + 1) i - seqHat n i) normalTrue =
        6 * (Real.exp ((n : ℝ) + 1) - Real.exp (n : ℝ)) +
          (1 / ((n : ℝ) + 1) - 1 / (n : ℝ)) := by
      unfold iprod seqHat normalTrue
      simp [Fin.sum_univ_three, Nat.cast_add, Nat.cast_one]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_n : (1 : ℝ) ≤ Real.exp (n : ℝ) := by
      have := Real.add_one_le_exp (n : ℝ); linarith
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hdiff_exp : (1 : ℝ) ≤ Real.exp ((n : ℝ) + 1) - Real.exp (n : ℝ) := by
      rw [Real.exp_add]
      nlinarith
    have hinv_le : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hn_ge1
    have hinv_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma exists_descent_along_path {d : ℕ} (G : CRN d) (w : Fin d → ℝ)
    {y z : Fin d → ℝ} (hreach : Reachable G y z)
    (hmax : ∀ r ∈ G.reactions, iprod w r.1 ≤ iprod w y)
    (hlt : iprod w z < iprod w y) :
    ∃ r ∈ G.reactions, IsWMaximal G w r.1 ∧ iprod w (fun i => r.2 i - r.1 i) < 0 := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hlt (lt_irrefl _)
  | @head a b hstep hrest ih =>
    by_cases heq : iprod w b < iprod w a
    · refine ⟨(a, b), hstep, ⟨⟨b, hstep⟩, hmax⟩, ?_⟩
      rw [iprod_sub]; linarith
    · have hba : iprod w b = iprod w a := by
        have hle : iprod w b ≤ iprod w a := by
          rcases Relation.ReflTransGen.cases_head hrest with rfl | ⟨c, hnext, _⟩
          · linarith
          · exact hmax (b, c) hnext
        linarith
      exact ih (fun r hr => by rw [hba]; exact hmax r hr) (by linarith)

theorem solution_strongly_connected_implies_strongly_endotactic :
    StatementStronglyConnectedImpliesSE := by
  intro d G hSC w ⟨r0, hr0, hne0⟩
  have hnonempty : G.reactions.Nonempty := ⟨r0, hr0⟩
  obtain ⟨rmax, hrmax_mem, hrmax_ge⟩ := Finset.exists_max_image G.reactions (fun r => iprod w r.1) hnonempty
  constructor
  · intro r hr hmax
    obtain ⟨r', hr', heq⟩ := hSC.1 r hr
    have hle := hmax.2 r' hr'
    rw [heq] at hle
    rw [iprod_sub]
    linarith
  · have hstrict : ∃ r1 ∈ G.reactions, iprod w r1.1 < iprod w rmax.1 := by
      by_contra hall
      push Not at hall
      have heq_all : ∀ r ∈ G.reactions, iprod w r.1 = iprod w rmax.1 :=
        fun r hr => le_antisymm (hrmax_ge r hr) (hall r hr)
      obtain ⟨r0', hr0', hr0'_eq⟩ := hSC.1 r0 hr0
      have h1 := heq_all r0 hr0
      have h2 := heq_all r0' hr0'
      rw [hr0'_eq] at h2
      apply hne0
      rw [iprod_sub, h1, h2, sub_self]
    rcases hstrict with ⟨r1, hr1, hlt⟩
    have hreach := hSC.2 rmax hrmax_mem r1 hr1
    exact exists_descent_along_path G w hreach hrmax_ge hlt

end BioProblems.StronglyEndotacticTierStructure
