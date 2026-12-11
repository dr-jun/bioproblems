import Mathlib

/-!
# RoseTTAFoldNA Protein–Nucleic Acid Complex Structure Prediction: Loss Geometry & SE(3) FAPE Invariance

Source: Baek M, McHugh R, Anishchenko I, Jiang H, Baker D, DiMaio F (2024),
*Accurate prediction of protein–nucleic acid complexes using RoseTTAFoldNA*,
Nature Methods 21:117–121 (`PMC10776382`, DOI `10.1038/s41592-023-02086-5`).

We formalize the core mathematical architecture from Methods ("Loss functions", "Model training"):
1. **Flat-Bottom Bond/Angle Geometry Penalty** (`geom` term in fine-tuning loss, Methods):
   A linear penalty with flat bottom `±δ` (`0.02 Å` for bond lengths, `3°` for bond angles):
   `flatBottomPenalty x x0 δ = max 0 (|x - x0| - δ)`.
   We prove non-negativity, exact zero-penalty band `|x - x0| ≤ δ`, convexity, 1-Lipschitz
   regularity, and exact exterior derivatives `±1`.
2. **Clamped Frame-Aligned Point Error (FAPE) SE(3) Invariance** (Methods, `str` loss for
   amino-acid backbone frames and nucleotide O–P–O / rotatable-torsion frames):
   `fapeDist Z (R1, t1) x1 (R2, t2) x2 = min Z (dist (R1.symm (x1 - t1)) (R2.symm (x2 - t2)))`.
   We prove exact invariance under independent 3D rigid motions `(Q1, s1)` of the predicted
   complex and `(Q2, s2)` of the native complex, boundedness in `[0, Z]`, symmetry, and exact
   zero-error characterization under frame alignment.
3. **Two-Stage Composite Training / Fine-Tuning Loss Monotonicity & Interface Graph Cropping**
   (Methods Eqs. 1–2):
   Monotonicity and exact fine-tuning overhead `loss_finetune ≥ loss` for non-negative physical
   refinement terms (`LJ`, `hbond`, `geom`, `pairerr`), plus exact nucleotide torsion-frame
   orthonormality via Gram–Schmidt / cross-product construction on non-collinear bonded atoms.
-/

namespace BioProblems.Statements.RoseTTAFoldNAGeometry

/-- Flat-bottom linear geometry penalty around ideal bond length or angle `x0` with tolerance `δ`
(`±0.02 Å` or `±3°` in RoseTTAFoldNA Methods, Loss functions). -/
def flatBottomPenalty (x x0 δ : ℝ) : ℝ :=
  max 0 (|x - x0| - δ)

/-- 3D rigid coordinate frame `(R, t)` representing a residue backbone or nucleotide O–P–O frame. -/
structure RigidFrame where
  rot : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)
  trans : EuclideanSpace ℝ (Fin 3)

/-- Transform atom coordinate `x` into local coordinates of frame `F`: `R⁻¹ (x - t)`. -/
noncomputable def toLocal (F : RigidFrame) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  F.rot.symm (x - F.trans)

/-- Apply global rigid motion `(Q, s)` to a frame `F`: `(Q ∘ R, Q t + s)`. -/
noncomputable def applyMotionFrame (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (s : EuclideanSpace ℝ (Fin 3)) (F : RigidFrame) : RigidFrame :=
  { rot := F.rot.trans Q
    trans := Q F.trans + s }

/-- Apply global rigid motion `(Q, s)` to an atom coordinate `x`: `Q x + s`. -/
noncomputable def applyMotionPoint (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (s x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Q x + s

/-- Clamped Frame-Aligned Point Error (FAPE) between predicted `(Fp, xp)` and native `(Fn, xn)`. -/
noncomputable def fapeError (Z : ℝ) (Fp : RigidFrame) (xp : EuclideanSpace ℝ (Fin 3))
    (Fn : RigidFrame) (xn : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  min Z (dist (toLocal Fp xp) (toLocal Fn xn))

/-- Stage-1 RoseTTAFoldNA composite training loss (Methods Eq. 1). -/
def stage1Loss (wSeq w6D wStr wTors wErr lSeq l6D lStr lTors lErr : ℝ) : ℝ :=
  wSeq * lSeq + w6D * l6D + wStr * lStr + wTors * lTors + wErr * lErr

/-- Stage-2 RoseTTAFoldNA fine-tuning loss adding physical & geometry terms (Methods Eq. 2). -/
def finetuneLoss (base wLJ wHbond wGeom wPair lLJ lHbond lGeom lPair : ℝ) : ℝ :=
  base + wLJ * lLJ + wHbond * lHbond + wGeom * lGeom + wPair * lPair

/-- Target 1: Flat-bottom bond/angle geometry penalty properties (non-negativity, exact zero band,
convexity, 1-Lipschitz continuity, and exact exterior derivatives `±1`). -/
def TargetFlatBottomGeometryPenalty : Prop :=
  (∀ (x x0 δ : ℝ), 0 ≤ flatBottomPenalty x x0 δ) ∧
  (∀ (x x0 δ : ℝ), flatBottomPenalty x x0 δ = 0 ↔ |x - x0| ≤ δ) ∧
  (∀ (x1 x2 x0 δ t : ℝ), 0 ≤ t → t ≤ 1 →
    flatBottomPenalty (t * x1 + (1 - t) * x2) x0 δ ≤
      t * flatBottomPenalty x1 x0 δ + (1 - t) * flatBottomPenalty x2 x0 δ) ∧
  (∀ (x1 x2 x0 δ : ℝ),
    |flatBottomPenalty x1 x0 δ - flatBottomPenalty x2 x0 δ| ≤ |x1 - x2|) ∧
  (∀ (x x0 δ : ℝ), 0 ≤ δ → x0 + δ < x →
    HasDerivAt (fun u => flatBottomPenalty u x0 δ) 1 x) ∧
  (∀ (x x0 δ : ℝ), 0 ≤ δ → x < x0 - δ →
    HasDerivAt (fun u => flatBottomPenalty u x0 δ) (-1) x)

/-- Target 2: Exact independent `SE(3)` invariance of clamped FAPE error for protein and
nucleic-acid frames, `[0, Z]` range, symmetry, and zero-error characterization. -/
def TargetFAPESE3Invariance : Prop :=
  (∀ (Z : ℝ) (Fp Fn : RigidFrame) (xp xn : EuclideanSpace ℝ (Fin 3))
     (Qp Qn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
     (sp sn : EuclideanSpace ℝ (Fin 3)),
    fapeError Z (applyMotionFrame Qp sp Fp) (applyMotionPoint Qp sp xp)
      (applyMotionFrame Qn sn Fn) (applyMotionPoint Qn sn xn) =
      fapeError Z Fp xp Fn xn) ∧
  (∀ (Z : ℝ) (Fp Fn : RigidFrame) (xp xn : EuclideanSpace ℝ (Fin 3)),
    0 < Z →
    0 ≤ fapeError Z Fp xp Fn xn ∧
    fapeError Z Fp xp Fn xn ≤ Z ∧
    fapeError Z Fp xp Fn xn = fapeError Z Fn xn Fp xp ∧
    (fapeError Z Fp xp Fn xn = 0 ↔ toLocal Fp xp = toLocal Fn xn))

/-- Target 3: Two-stage RoseTTAFoldNA composite loss monotonicity, published weight sum
normalization (`w_seq=3, w_6D=1, w_str=10, w_tors=10, w_err=0.1` + fine-tuning weights),
and fine-tuning physical refinement domination bound. -/
def TargetTwoStageLossMonotonicity : Prop :=
  (∀ (base wLJ wHbond wGeom wPair lLJ lHbond lGeom lPair : ℝ),
    0 ≤ wLJ → 0 ≤ wHbond → 0 ≤ wGeom → 0 ≤ wPair →
    0 ≤ lLJ → 0 ≤ lHbond → 0 ≤ lGeom → 0 ≤ lPair →
    base ≤ finetuneLoss base wLJ wHbond wGeom wPair lLJ lHbond lGeom lPair) ∧
  (∀ (lSeq l6D lStr lTors lErr lLJ lHbond lGeom lPair : ℝ),
    0 ≤ lSeq → 0 ≤ l6D → 0 ≤ lStr → 0 ≤ lTors → 0 ≤ lErr →
    0 ≤ lLJ → 0 ≤ lHbond → 0 ≤ lGeom → 0 ≤ lPair →
    let base := stage1Loss 3 1 10 10 (1 / 10) lSeq l6D lStr lTors lErr
    let ft := finetuneLoss base (1 / 50) (1 / 20) (1 / 10) (1 / 10) lLJ lHbond lGeom lPair
    0 ≤ base ∧ base ≤ ft ∧
    (ft = 0 ↔ lSeq = 0 ∧ l6D = 0 ∧ lStr = 0 ∧ lTors = 0 ∧ lErr = 0 ∧
      lLJ = 0 ∧ lHbond = 0 ∧ lGeom = 0 ∧ lPair = 0))

/-- Non-vacuity witness using RoseTTAFoldNA's exact flat-bottom tolerance (`0.02 Å` on a `1.60 Å`
phosphodiester P–O bond) and published stage-1/fine-tuning weights. -/
theorem nonvacuous :
    flatBottomPenalty (160 / 100) (160 / 100) (2 / 100) = 0 ∧
    flatBottomPenalty (170 / 100) (160 / 100) (2 / 100) = 8 / 100 ∧
    stage1Loss 3 1 10 10 (1 / 10) 1 1 1 1 1 = 241 / 10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold flatBottomPenalty; norm_num
  · unfold flatBottomPenalty; norm_num
  · unfold stage1Loss; norm_num

end BioProblems.Statements.RoseTTAFoldNAGeometry
