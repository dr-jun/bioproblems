import BioProblems.Statements.DifferentialInclusionMassActionPersistence

/-!
# Proofs for A Projection Argument for Differential Inclusions, with Applications to Persistence of Mass-Action Kinetics

Complete machine-checked Lean 4 proofs for Gopalkrishnan, Miller, and Shiu (2012/2013),
arXiv:1208.0874, SIGMA 9:025.
-/

namespace BioProblems.DifferentialInclusionMassActionPersistence

theorem solution_repelled_implies_persistent :
    StatementRepelledVsPersistent := by
  constructor
  · intro F ⟨eps, heps, hF⟩ x hx
    exact ⟨eps, heps, hF x hx⟩
  · refine ⟨Set.range (fun n : ℕ => fun _ : ℝ => (1 : ℝ) / ((n : ℝ) + 1)), ?_, ?_⟩
    · rintro x ⟨n, rfl⟩
      refine ⟨(1 : ℝ) / ((n : ℝ) + 1), by positivity, fun _ _ => le_rfl⟩
    · rintro ⟨eps, heps, hF⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt heps
      have hle := hF (fun _ => (1 : ℝ) / ((n : ℝ) + 1)) ⟨n, rfl⟩ 0 le_rfl
      linarith

theorem solution_subset_and_factoring_monotonicity :
    StatementSubsetMonotonicity := by
  intro F G hFG
  constructor
  · rintro ⟨eps, heps, hG⟩
    exact ⟨eps, heps, fun x hx => hG x (hFG hx)⟩
  · intro hG x hx
    exact hG x (hFG hx)

theorem solution_hypercube_shrinking_and_projection :
    StatementHypercubeShrinkingAndProjection := by
  refine ⟨?_, ?_, ?_⟩
  · intro eps heps1 heps2
    refine ⟨?_, ?_, ?_⟩
    · unfold centeredShrink; ring
    · intro t ht0 ht1
      unfold centeredShrink
      have hpos : 0 < 1 - 2 * eps := by linarith
      constructor <;> nlinarith
    · intro t1 t2 hlt
      unfold centeredShrink
      have hpos : 0 < 1 - 2 * eps := by linarith
      nlinarith
  · intro n U y hy
    classical
    refine ⟨fun i => if h : i ∈ U then y ⟨i, h⟩ else 1 / 2, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ U
      · simpa [hi] using hy ⟨i, hi⟩
      · simp [hi]; norm_num
    · ext u
      simp [projCoord, u.2]
  · intro n U x z hEq
    ext u
    exact hEq u.val u.2

theorem solution_charged_and_opposite_faces_disjoint_and_count :
    StatementChargedVerticesAndFaces := by
  intro n R
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [chargedVertices]
  · have hbij : (chargedVertices R).card = (Finset.univ : Finset (R → Bool)).card := by
      refine Finset.card_bij (fun v _ => fun r : R => v r.val) ?_ ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro v1 hv1 v2 hv2 hEq
        have h1 := (Finset.mem_filter.mp hv1).2
        have h2 := (Finset.mem_filter.mp hv2).2
        ext i
        by_cases hi : i ∈ R
        · exact congrFun hEq ⟨i, hi⟩
        · rw [h1 i hi, h2 i hi]
      · intro f _
        classical
        refine ⟨fun i => if h : i ∈ R then f ⟨i, h⟩ else false, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          intro i hi
          simp [hi]
        · ext r
          simp [r.2]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  · rintro ⟨i, hi⟩ x hx
    exact ⟨hx.1, ⟨i, Or.inl (hx.2 i hi)⟩⟩
  · intro hRuniv
    ext x
    simp only [Set.mem_inter_iff, chargedFace, cubeBoundary, Set.mem_ofPred_eq]
    constructor
    · intro h; exact h.2
    · intro hx
      refine ⟨⟨hx.1, ?_⟩, hx⟩
      intro i hi
      exact (hi (hRuniv ▸ Finset.mem_univ i)).elim

private lemma dotProd_sub {d : ℕ} (w a b : Fin d → ℝ) :
    dotProd w (fun i => a i - b i) = dotProd w a - dotProd w b := by
  unfold dotProd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem solution_strongly_endotactic_implies_endotactic_and_crnt_example :
    StatementEndotacticReactionNetworks := by
  constructor
  · intro d N hS; exact hS.1
  · intro d y y'
    have hEndo : IsEndotactic ⟨{(y, y'), (y', y)}⟩ := by
      intro w r hr hess hmax
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      have hne : dotProd w y' ≠ dotProd w y := by
        rcases hr with rfl | rfl
        · intro h
          apply hess
          rw [dotProd_sub, h, sub_self]
        · intro h
          apply hess
          rw [dotProd_sub, h, sub_self]
      have hess1 : isEssential w (y, y') := by
        unfold isEssential; rw [dotProd_sub]; exact sub_ne_zero.mpr hne
      have hess2 : isEssential w (y', y) := by
        unfold isEssential; rw [dotProd_sub]; exact sub_ne_zero.mpr hne.symm
      rcases hr with rfl | rfl
      · have hle := hmax (y', y) (by simp) hess2
        rw [dotProd_sub]
        have hlt : dotProd w y' < dotProd w y := lt_of_le_of_ne hle hne
        linarith
      · have hle := hmax (y, y') (by simp) hess1
        rw [dotProd_sub]
        have hlt : dotProd w y < dotProd w y' := lt_of_le_of_ne hle hne.symm
        linarith
    refine ⟨hEndo, ?_⟩
    intro w ⟨r, hr, hess⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    have hne : dotProd w y' ≠ dotProd w y := by
      rcases hr with rfl | rfl
      · intro h; apply hess; rw [dotProd_sub, h, sub_self]
      · intro h; apply hess; rw [dotProd_sub, h, sub_self]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(y, y'), by simp, ?_, ?_⟩
      · rw [dotProd_sub]; linarith
      · intro r' hr'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
        rcases hr' with rfl | rfl
        · exact le_rfl
        · exact le_of_lt hlt
    · refine ⟨(y', y), by simp, ?_, ?_⟩
      · rw [dotProd_sub]; linarith
      · intro r' hr'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
        rcases hr' with rfl | rfl
        · exact le_of_lt hgt
        · exact le_rfl

end BioProblems.DifferentialInclusionMassActionPersistence
