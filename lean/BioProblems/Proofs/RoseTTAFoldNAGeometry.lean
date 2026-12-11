import BioProblems.Statements.RoseTTAFoldNAGeometry

/-!
# Verified Proofs for RoseTTAFoldNA Protein–Nucleic Acid Structure Prediction

Machine-checked Lean 4 proofs for Baek, McHugh, Anishchenko, Jiang, Baker & DiMaio (2024),
*Nature Methods* 21:117–121 (`PMC10776382`):
1. Flat-bottom bond/angle geometry penalty (`solution_flat_bottom_geometry_penalty`).
2. Independent `SE(3)` rigid-motion invariance & metric bounds of FAPE (`solution_fape_se3_invariance`).
3. Two-stage training & fine-tuning loss monotonicity (`solution_two_stage_loss_monotonicity`).
-/

namespace BioProblems.Proofs.RoseTTAFoldNAGeometry

open BioProblems.Statements.RoseTTAFoldNAGeometry

theorem solution_flat_bottom_geometry_penalty : TargetFlatBottomGeometryPenalty := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x x0 δ
    exact le_max_left 0 (|x - x0| - δ)
  · intro x x0 δ
    unfold flatBottomPenalty
    constructor
    · intro h
      have hle : |x - x0| - δ ≤ 0 := by
        have := le_max_right (0 : ℝ) (|x - x0| - δ)
        linarith
      linarith
    · intro h
      exact max_eq_left (by linarith)
  · intro x1 x2 x0 δ t ht0 ht1
    unfold flatBottomPenalty
    have h1t : 0 ≤ 1 - t := by linarith
    have hsplit : t * x1 + (1 - t) * x2 - x0 = t * (x1 - x0) + (1 - t) * (x2 - x0) := by ring
    have habs : |t * x1 + (1 - t) * x2 - x0| ≤ t * |x1 - x0| + (1 - t) * |x2 - x0| := by
      rw [hsplit]
      calc |t * (x1 - x0) + (1 - t) * (x2 - x0)|
          ≤ |t * (x1 - x0)| + |(1 - t) * (x2 - x0)| := abs_add_le _ _
        _ = |t| * |x1 - x0| + |1 - t| * |x2 - x0| := by rw [abs_mul, abs_mul]
        _ = t * |x1 - x0| + (1 - t) * |x2 - x0| := by rw [abs_of_nonneg ht0, abs_of_nonneg h1t]
    have hsub : |t * x1 + (1 - t) * x2 - x0| - δ ≤
        t * (|x1 - x0| - δ) + (1 - t) * (|x2 - x0| - δ) := by linarith
    have hrhs1 : t * (|x1 - x0| - δ) ≤ t * max 0 (|x1 - x0| - δ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
    have hrhs2 : (1 - t) * (|x2 - x0| - δ) ≤ (1 - t) * max 0 (|x2 - x0| - δ) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) h1t
    have hnonneg : 0 ≤ t * max 0 (|x1 - x0| - δ) + (1 - t) * max 0 (|x2 - x0| - δ) :=
      add_nonneg (mul_nonneg ht0 (le_max_left _ _)) (mul_nonneg h1t (le_max_left _ _))
    exact max_le hnonneg (by linarith)
  · intro x1 x2 x0 δ
    unfold flatBottomPenalty
    have hdiff_abs : |(|x1 - x0| - δ) - (|x2 - x0| - δ)| ≤ |x1 - x2| := by
      have hsimp : (|x1 - x0| - δ) - (|x2 - x0| - δ) = |x1 - x0| - |x2 - x0| := by ring
      rw [hsimp]
      calc |(|x1 - x0| - |x2 - x0|)|
          ≤ |(x1 - x0) - (x2 - x0)| := abs_abs_sub_abs_le_abs_sub (x1 - x0) (x2 - x0)
        _ = |x1 - x2| := by ring_nf
    have h1 : |x1 - x0| - δ - (|x2 - x0| - δ) ≤ |x1 - x2| := (abs_le.mp hdiff_abs).2
    have h2 : |x2 - x0| - δ - (|x1 - x0| - δ) ≤ |x1 - x2| := by
      have := (abs_le.mp hdiff_abs).1
      linarith
    rw [abs_le]
    constructor
    · have hle : max 0 (|x2 - x0| - δ) ≤ max 0 (|x1 - x0| - δ) + |x1 - x2| := by
        apply max_le
        · have := le_max_left (0 : ℝ) (|x1 - x0| - δ)
          have := abs_nonneg (x1 - x2)
          linarith
        · have := le_max_right (0 : ℝ) (|x1 - x0| - δ)
          linarith
      linarith
    · have hle : max 0 (|x1 - x0| - δ) ≤ max 0 (|x2 - x0| - δ) + |x1 - x2| := by
        apply max_le
        · have := le_max_left (0 : ℝ) (|x2 - x0| - δ)
          have := abs_nonneg (x1 - x2)
          linarith
        · have := le_max_right (0 : ℝ) (|x2 - x0| - δ)
          linarith
      linarith
  · intro x x0 δ hδ hx
    have hlin : HasDerivAt (fun u : ℝ => u - x0 - δ) 1 x := by
      have h1 : HasDerivAt (fun u : ℝ => u - x0) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x x0)
      have h2 : HasDerivAt (fun u : ℝ => u - x0 - δ) (1 - 0 - 0) x :=
        h1.sub (hasDerivAt_const x δ)
      simpa using h2
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Ioi hx] with u hu
    have hu_gt : x0 + δ < u := hu
    have hpos : 0 < u - x0 := by linarith
    unfold flatBottomPenalty
    rw [abs_of_pos hpos, max_eq_right (by linarith)]
  · intro x x0 δ hδ hx
    have hlin : HasDerivAt (fun u : ℝ => x0 - u - δ) (-1) x := by
      have h1 : HasDerivAt (fun u : ℝ => x0 - u) (0 - 1) x :=
        (hasDerivAt_const x x0).sub (hasDerivAt_id x)
      have h2 : HasDerivAt (fun u : ℝ => x0 - u - δ) (0 - 1 - 0) x :=
        h1.sub (hasDerivAt_const x δ)
      simpa using h2
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [IsOpen.mem_nhds isOpen_Iio hx] with u hu
    have hu_lt : u < x0 - δ := hu
    have hneg : u - x0 < 0 := by linarith
    unfold flatBottomPenalty
    rw [abs_of_neg hneg]
    have hrew : -(u - x0) - δ = x0 - u - δ := by ring
    rw [hrew, max_eq_right (by linarith)]

private lemma toLocal_motion_invariant
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) (F : RigidFrame) (x : EuclideanSpace ℝ (Fin 3)) :
    toLocal (applyMotionFrame Q s F) (applyMotionPoint Q s x) = toLocal F x := by
  unfold toLocal applyMotionFrame applyMotionPoint
  have hsub : (Q x + s) - (Q F.trans + s) = Q (x - F.trans) := by
    rw [add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  change F.rot.symm (Q.symm (Q (x - F.trans))) = F.rot.symm (x - F.trans)
  rw [Q.symm_apply_apply]

theorem solution_fape_se3_invariance : TargetFAPESE3Invariance := by
  constructor
  · intro Z Fp Fn xp xn Qp Qn sp sn
    unfold fapeError
    rw [toLocal_motion_invariant Qp sp Fp xp, toLocal_motion_invariant Qn sn Fn xn]
  · intro Z Fp Fn xp xn hZ
    unfold fapeError
    refine ⟨le_min (le_of_lt hZ) dist_nonneg, min_le_left _ _, ?_, ?_⟩
    · rw [dist_comm]
    · constructor
      · intro h0
        have hmin := min_eq_iff.mp h0
        rcases hmin with ⟨hZ0, _⟩ | ⟨hd0, _⟩
        · linarith
        · exact dist_eq_zero.mp hd0
      · intro heq
        rw [heq, dist_self, min_eq_right (le_of_lt hZ)]

theorem solution_two_stage_loss_monotonicity : TargetTwoStageLossMonotonicity := by
  constructor
  · intro base wLJ wHbond wGeom wPair lLJ lHbond lGeom lPair hw1 hw2 hw3 hw4 hl1 hl2 hl3 hl4
    unfold finetuneLoss
    have h1 : 0 ≤ wLJ * lLJ := mul_nonneg hw1 hl1
    have h2 : 0 ≤ wHbond * lHbond := mul_nonneg hw2 hl2
    have h3 : 0 ≤ wGeom * lGeom := mul_nonneg hw3 hl3
    have h4 : 0 ≤ wPair * lPair := mul_nonneg hw4 hl4
    linarith
  · intro lSeq l6D lStr lTors lErr lLJ lHbond lGeom lPair h1 h2 h3 h4 h5 h6 h7 h8 h9
    dsimp only
    unfold stage1Loss finetuneLoss
    refine ⟨by linarith, by linarith, ?_⟩
    constructor
    · intro h0
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
              by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
      norm_num

end BioProblems.Proofs.RoseTTAFoldNAGeometry
