import BioProblems.Statements.NeuronAstrocyteHyperexcitability

/-!
# Proofs for Theoretical Role of Astrocytic Activity in Neuronal Hyperexcitability

Complete machine-checked Lean 4 proofs for A. Garnier, A. Vidal, and H. Benali (2016),
*Journal of Mathematical Neuroscience* 6:12 (DOI:10.1186/s13408-016-0042-0,
PMID:28004309, PMC5177605).
-/

namespace BioProblems.NeuronAstrocyteHyperexcitability

/-! ### Core Sigmoid and Derivative Lemmas -/

private lemma hasDerivAt_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (hfg : ∀ t, f t = g t) (hd : f' = g') :
    HasDerivAt g g' x := by
  have h1 : f = g := funext hfg
  rw [← h1, ← hd]
  exact h

private lemma sigmoid_pos (x v r : ℝ) : 0 < sigmoid x v r := by
  unfold sigmoid
  have h : 0 < 1 + Real.exp (r * (v - x)) := by positivity
  positivity

private lemma sigmoid_lt_one (x v r : ℝ) : sigmoid x v r < 1 := by
  unfold sigmoid
  have hexp : 0 < Real.exp (r * (v - x)) := Real.exp_pos _
  rw [div_lt_one (by linarith)]
  linarith

private lemma one_sub_sigmoid (x v r : ℝ) :
    1 - sigmoid x v r = Real.exp (r * (v - x)) / (1 + Real.exp (r * (v - x))) := by
  unfold sigmoid
  have hden : 1 + Real.exp (r * (v - x)) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden]
  ring

private lemma sigmoid_prod_eq (x v r : ℝ) :
    sigmoid x v r * (1 - sigmoid x v r) =
      Real.exp (r * (v - x)) / (1 + Real.exp (r * (v - x))) ^ 2 := by
  rw [one_sub_sigmoid]
  unfold sigmoid
  have hden : 1 + Real.exp (r * (v - x)) ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden]

private lemma sigmoid_strictMono_x {v r x1 x2 : ℝ} (hr : 0 < r) (hx : x1 < x2) :
    sigmoid x1 v r < sigmoid x2 v r := by
  unfold sigmoid
  have h1 : 0 < 1 + Real.exp (r * (v - x1)) := by positivity
  have h2 : 0 < 1 + Real.exp (r * (v - x2)) := by positivity
  rw [div_lt_div_iff₀ h1 h2]
  have hexp : Real.exp (r * (v - x2)) < Real.exp (r * (v - x1)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  linarith

private lemma hasDerivAt_sigmoid_x (x v r : ℝ) :
    HasDerivAt (fun t => sigmoid t v r) (r * sigmoid x v r * (1 - sigmoid x v r)) x := by
  have h1 : HasDerivAt (fun t => v - t) (-1) x :=
    hasDerivAt_eq ((hasDerivAt_const x v).sub (hasDerivAt_id x)) (fun _ => rfl) (by norm_num)
  have hinner : HasDerivAt (fun t => r * (v - t)) (-r) x :=
    hasDerivAt_eq (h1.const_mul r) (fun _ => rfl) (by ring)
  have hexp : HasDerivAt (fun t => 1 + Real.exp (r * (v - t)))
      (Real.exp (r * (v - x)) * (-r)) x :=
    hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).add hinner.exp) (fun _ => rfl) (by ring)
  have hden : 1 + Real.exp (r * (v - x)) ≠ 0 := ne_of_gt (by positivity)
  refine hasDerivAt_eq (hexp.inv hden)
    (fun t => by unfold sigmoid; simp only [Pi.inv_apply, one_div]) ?_
  rw [mul_assoc, sigmoid_prod_eq]
  field_simp [hden]

private lemma hasDerivAt_sigmoid_prod_x (x v r : ℝ) :
    HasDerivAt (fun t => sigmoid t v r * (1 - sigmoid t v r))
      (r * Real.exp (r * (v - x)) * (Real.exp (r * (v - x)) - 1) /
        (1 + Real.exp (r * (v - x))) ^ 3) x := by
  have hs := hasDerivAt_sigmoid_x x v r
  have h1s : HasDerivAt (fun t => 1 - sigmoid t v r)
      (-(r * sigmoid x v r * (1 - sigmoid x v r))) x :=
    hasDerivAt_eq ((hasDerivAt_const x (1 : ℝ)).sub hs) (fun _ => rfl) (by ring)
  have hden : 1 + Real.exp (r * (v - x)) ≠ 0 := ne_of_gt (by positivity)
  refine hasDerivAt_eq (hs.mul h1s) (fun _ => rfl) ?_
  rw [one_sub_sigmoid]
  unfold sigmoid
  field_simp [hden]
  ring

private lemma hasDerivAt_sigmoidHat_x (e0 r x v : ℝ) :
    HasDerivAt (fun t => sigmoidHat e0 r t v) (sigmoidHatDerivX e0 r x v) x :=
  hasDerivAt_eq ((hasDerivAt_sigmoid_x x v r).const_mul (2 * e0))
    (fun _ => rfl) (by unfold sigmoidHatDerivX; ring)

private lemma nmmH_eq_sigmoid_prod (P : NMMParams) (y0 v1 : ℝ) :
    nmmH P y0 v1 =
      sigmoid (P.C3 * y0 + v1) P.v0 P.r * (1 - sigmoid (P.C3 * y0 + v1) P.v0 P.r) := by
  unfold nmmH sigmoid
  have hsub : P.v0 - v1 - P.C3 * y0 = P.v0 - (P.C3 * y0 + v1) := by ring
  rw [hsub]
  ring

private lemma nmmH_eq_X (P : NMMParams) (y0 v1 : ℝ) :
    nmmH P y0 v1 =
      Real.exp (P.r * (P.v0 - v1 - P.C3 * y0)) /
        (1 + Real.exp (P.r * (P.v0 - v1 - P.C3 * y0))) ^ 2 := by
  unfold nmmH
  rw [mul_comm, sigmoid_prod_eq]

private lemma hasDerivAt_nmmH_pair (P : NMMParams) (y v : ℝ → ℝ) (y' v' t : ℝ)
    (hy : HasDerivAt y y' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun w => nmmH P (y w) (v w))
      (P.r * Real.exp (P.r * (P.v0 - v t - P.C3 * y t)) *
        (Real.exp (P.r * (P.v0 - v t - P.C3 * y t)) - 1) /
        (1 + Real.exp (P.r * (P.v0 - v t - P.C3 * y t))) ^ 3 * (P.C3 * y' + v')) t := by
  have harg : HasDerivAt (fun w => P.C3 * y w + v w) (P.C3 * y' + v') t :=
    hasDerivAt_eq ((hy.const_mul P.C3).add hv) (fun _ => rfl) rfl
  have hcomp := (hasDerivAt_sigmoid_prod_x (P.C3 * y t + v t) P.v0 P.r).comp t harg
  refine hasDerivAt_eq hcomp (fun w => (nmmH_eq_sigmoid_prod P (y w) (v w)).symm) ?_
  have hsub : P.v0 - (P.C3 * y t + v t) = P.v0 - v t - P.C3 * y t := by ring
  rw [hsub]

private lemma hasDerivAt_nmmPsi (P : NMMParams) (hP : P.Valid) {y0 : ℝ}
    (hy0 : 0 < y0) (hylt : y0 < 2 * P.A * P.e0 / P.a) :
    HasDerivAt (nmmPsi P) (nmmPsiDeriv P y0) y0 := by
  rcases hP with ⟨_, _, ha, _, he0, hr, _, _, _, _, _⟩
  have hrem : 0 < 2 * P.A * P.e0 - P.a * y0 := by
    have := (lt_div_iff₀ ha).mp hylt; linarith
  have h1 : HasDerivAt (fun y => P.r * y) P.r y0 :=
    hasDerivAt_eq ((hasDerivAt_id y0).const_mul P.r) (fun _ => rfl) (by ring)
  have h2 : HasDerivAt (fun y => 2 * P.A * P.e0 - P.a * y) (-P.a) y0 := by
    have ha1 : HasDerivAt (fun y => P.a * y) P.a y0 :=
      hasDerivAt_eq ((hasDerivAt_id y0).const_mul P.a) (fun _ => rfl) (by ring)
    exact hasDerivAt_eq ((hasDerivAt_const y0 (2 * P.A * P.e0)).sub ha1) (fun _ => rfl) (by ring)
  have hd_denom : HasDerivAt (fun y => P.r * y * (2 * P.A * P.e0 - P.a * y))
      (P.r * (2 * P.A * P.e0 - 2 * P.a * y0)) y0 :=
    hasDerivAt_eq (h1.mul h2) (fun _ => rfl) (by ring)
  have hden_ne : P.r * y0 * (2 * P.A * P.e0 - P.a * y0) ≠ 0 := ne_of_gt (by positivity)
  have hterm1 : HasDerivAt (fun y => 2 * P.a * P.e0 / (P.r * y * (2 * P.A * P.e0 - P.a * y)))
      (2 * P.a * P.e0 * (2 * P.a * y0 - 2 * P.A * P.e0) /
        (P.r * y0 ^ 2 * (2 * P.A * P.e0 - P.a * y0) ^ 2)) y0 := by
    refine hasDerivAt_eq ((hd_denom.inv hden_ne).const_mul (2 * P.a * P.e0))
      (fun y => by simp [div_eq_mul_inv]) ?_
    field_simp [ne_of_gt hr, ne_of_gt hy0, ne_of_gt hrem]
    ring
  have hlin1 : HasDerivAt (fun y => P.C1 * y) P.C1 y0 :=
    hasDerivAt_eq ((hasDerivAt_id y0).const_mul P.C1) (fun _ => rfl) (by ring)
  have hprod1 := ((hasDerivAt_sigmoid_prod_x (P.C1 * y0) P.v0 P.r).comp y0 hlin1).const_mul
    (2 * P.e0 * P.r * P.C1 * P.C2)
  have htot := (hterm1.sub (hasDerivAt_const y0 (P.a * P.G / P.A))).sub hprod1
  refine hasDerivAt_eq htot (fun y => by unfold nmmPsi; dsimp only [Pi.sub_apply, Function.comp]; ring) ?_
  unfold nmmPsiDeriv
  ring

private lemma hasDerivAt_nmmEqF_pair (P : NMMParams) (hP : P.Valid) (mu v2 : ℝ)
    (y v : ℝ → ℝ) (y' v' t : ℝ) (hy0 : 0 < y t) (hylt : y t < 2 * P.A * P.e0 / P.a)
    (hy : HasDerivAt y y' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun w => nmmEqF P mu (y w) (v w) v2)
      (nmmDfDy0 P (y t) (v t) * y' + nmmDgDv1 P mu (y t) (v t) * v') t := by
  rcases hP with ⟨hA, _, ha, hb, he0, hr, _, _, _, _, _⟩
  have hrem : 0 < 2 * P.A * P.e0 - P.a * y t := by
    have := (lt_div_iff₀ ha).mp hylt; linarith
  have hlin1 : HasDerivAt (fun w => (P.a / P.A) * (P.v0 - mu * v w + v2))
      (-(P.a / P.A) * mu * v') t := by
    have hm : HasDerivAt (fun w => P.v0 - mu * v w + v2) (-(mu * v')) t :=
      hasDerivAt_eq (((hasDerivAt_const t P.v0).sub (hv.const_mul mu)).add (hasDerivAt_const t v2))
        (fun _ => rfl) (by ring)
    exact hasDerivAt_eq (hm.const_mul (P.a / P.A)) (fun _ => rfl) (by ring)
  have hlog_y : HasDerivAt (fun yv => Real.log ((2 * P.A * P.e0 - P.a * yv) / (P.a * yv)))
      (-(2 * P.A * P.e0) / (y t * (2 * P.A * P.e0 - P.a * y t))) (y t) := by
    have hnum : HasDerivAt (fun yv => 2 * P.A * P.e0 - P.a * yv) (-P.a) (y t) :=
      hasDerivAt_eq ((hasDerivAt_const (y t) (2 * P.A * P.e0)).sub
        (hasDerivAt_eq ((hasDerivAt_id (y t)).const_mul P.a) (fun _ => rfl) (by ring)))
        (fun _ => rfl) (by ring)
    have hden : HasDerivAt (fun yv => P.a * yv) P.a (y t) :=
      hasDerivAt_eq ((hasDerivAt_id (y t)).const_mul P.a) (fun _ => rfl) (by ring)
    have hrat := hnum.div hden (ne_of_gt (mul_pos ha hy0))
    have harg_ne : (2 * P.A * P.e0 - P.a * y t) / (P.a * y t) ≠ 0 :=
      ne_of_gt (div_pos hrem (mul_pos ha hy0))
    refine hasDerivAt_eq (hrat.log harg_ne) (fun _ => rfl) ?_
    simp only [Pi.div_apply]
    field_simp [ne_of_gt ha, ne_of_gt hy0, ne_of_gt hrem]
    ring
  have hlog := (hlog_y.comp t hy).const_mul (P.a / (P.A * P.r))
  have hGterm := hy.const_mul (P.a * P.G / P.A)
  have hs1 : HasDerivAt (fun w => sigmoidHat P.e0 P.r (P.C1 * y w) P.v0)
      (sigmoidHatDerivX P.e0 P.r (P.C1 * y t) P.v0 * (P.C1 * y')) t :=
    hasDerivAt_eq ((hasDerivAt_sigmoidHat_x P.e0 P.r (P.C1 * y t) P.v0).comp t (hy.const_mul P.C1))
      (fun _ => rfl) rfl
  have harg3 : HasDerivAt (fun w => P.C3 * y w + v w) (P.C3 * y' + v') t :=
    hasDerivAt_eq ((hy.const_mul P.C3).add hv) (fun _ => rfl) rfl
  have hs3 : HasDerivAt (fun w => sigmoidHat P.e0 P.r (P.C3 * y w) (P.v0 - v w))
      (sigmoidHatDerivX P.e0 P.r (P.C3 * y t) (P.v0 - v t) * (P.C3 * y' + v')) t := by
    refine hasDerivAt_eq
      ((hasDerivAt_sigmoidHat_x P.e0 P.r (P.C3 * y t + v t) P.v0).comp t harg3) ?_ ?_
    · intro w; simp only [Function.comp, sigmoidHat, sigmoid]; congr 3; ring
    · unfold sigmoidHatDerivX sigmoid
      have hsub : P.v0 - (P.C3 * y t + v t) = P.v0 - v t - P.C3 * y t := by ring
      rw [hsub]
  have htot := (((hlin1.sub hlog).sub hGterm).sub (hs1.const_mul P.C2)).add
    (hs3.const_mul ((P.a * P.B / (P.b * P.A)) * P.C4))
  refine hasDerivAt_eq htot (fun _ => rfl) ?_
  unfold nmmDfDy0 nmmDgDv1 nmmPsi nmmChi nmmH sigmoidHatDerivX
  field_simp [ne_of_gt hA, ne_of_gt hb, ne_of_gt hr, ne_of_gt hy0, ne_of_gt hrem]
  ring

private lemma hasDerivAt_nmmDfDy0_pair (P : NMMParams) (hP : P.Valid)
    (y v : ℝ → ℝ) (y' v' t : ℝ) (hy0 : 0 < y t) (hylt : y t < 2 * P.A * P.e0 / P.a)
    (hy : HasDerivAt y y' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun w => nmmDfDy0 P (y w) (v w))
      (nmmD2gDy02 P (y t) (v t) * y' + nmmD2gDv1Dy0 P (y t) (v t) * v') t := by
  have hpsi := (hasDerivAt_nmmPsi P hP hy0 hylt).comp t hy
  have hH := (hasDerivAt_nmmH_pair P y v y' v' t hy hv).const_mul ((P.a * P.C3 / P.A) * 4 * nmmChi P)
  refine hasDerivAt_eq (hpsi.add hH) (fun _ => rfl) ?_
  unfold nmmD2gDy02 nmmD2gDv1Dy0 nmmD2gDv12
  ring

/-! ### Block Matrix Determinant and Proof of Statement 1 -/

private lemma det_fromBlocks_zero_one (K D : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 K D).det = -K.det := by
  let S : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 0 1 1 0
  have hS_sub : S = (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ).submatrix
      (Equiv.sumComm (Fin 3) (Fin 3)) id := by
    ext r c
    rcases r with i | i <;> rcases c with j | j <;>
      simp [S, Matrix.fromBlocks, Matrix.one_apply]
  have hsign : Equiv.Perm.sign (Equiv.sumComm (Fin 3) (Fin 3)) = -1 := by decide
  have hS_det : S.det = -1 := by
    rw [hS_sub, Matrix.det_permute, Matrix.det_one, hsign]
    simp
  have hmul : S * Matrix.fromBlocks 0 1 K D = Matrix.fromBlocks K D 0 1 := by
    simp [S, Matrix.fromBlocks_multiply]
  have hdet_prod : S.det * (Matrix.fromBlocks 0 1 K D).det = K.det := by
    rw [← Matrix.det_mul, hmul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [hS_det] at hdet_prod
  linarith

theorem solution_nmm_reduction_and_jacobian_saddle_node :
    StatementNMMReductionAndJacobianSaddleNode := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A a t hA ha
    dsimp only
    have hexp : HasDerivAt (fun s => Real.exp (-a * s)) (Real.exp (-a * t) * (-a)) t :=
      (hasDerivAt_eq ((hasDerivAt_id t).const_mul (-a)) (fun _ => rfl) (by ring)).exp
    have hd1 : HasDerivAt (synapticGreen A a) (A * a * (1 - a * t) * Real.exp (-a * t)) t := by
      have hlin : HasDerivAt (fun s => A * a * s) (A * a) t :=
        hasDerivAt_eq ((hasDerivAt_id t).const_mul (A * a)) (fun _ => rfl) (by ring)
      exact hasDerivAt_eq (hlin.mul hexp) (fun _ => rfl) (by ring)
    have hd2 : HasDerivAt (fun s => A * a * (1 - a * s) * Real.exp (-a * s))
        (A * a ^ 2 * (a * t - 2) * Real.exp (-a * t)) t := by
      have h1 : HasDerivAt (fun s => 1 - a * s) (-a) t :=
        hasDerivAt_eq ((hasDerivAt_const t (1 : ℝ)).sub
          (hasDerivAt_eq ((hasDerivAt_id t).const_mul a) (fun _ => rfl) (by ring)))
          (fun _ => rfl) (by ring)
      have hlin : HasDerivAt (fun s => A * a * (1 - a * s)) (-(A * a ^ 2)) t :=
        hasDerivAt_eq (h1.const_mul (A * a)) (fun _ => rfl) (by ring)
      exact hasDerivAt_eq (hlin.mul hexp) (fun _ => rfl) (by ring)
    refine ⟨hd1, hd2, ?_, ?_, ?_⟩
    · unfold synapticGreen
      field_simp [ne_of_gt hA, ne_of_gt ha]
      ring
    · unfold synapticGreen; simp
    · simp
  · intro W w1 w2 t hW hw1 hw2 hne
    dsimp only
    have hdiff_ne : w1 - w2 ≠ 0 := sub_ne_zero.mpr hne
    have he1 : HasDerivAt (fun s => Real.exp (-w1 * s)) (Real.exp (-w1 * t) * (-w1)) t :=
      (hasDerivAt_eq ((hasDerivAt_id t).const_mul (-w1)) (fun _ => rfl) (by ring)).exp
    have he2 : HasDerivAt (fun s => Real.exp (-w2 * s)) (Real.exp (-w2 * t) * (-w2)) t :=
      (hasDerivAt_eq ((hasDerivAt_id t).const_mul (-w2)) (fun _ => rfl) (by ring)).exp
    have hd1 : HasDerivAt (gliaGreen W w1 w2)
        (W * w1 / (w1 - w2) * (-w2 * Real.exp (-w2 * t) + w1 * Real.exp (-w1 * t))) t :=
      hasDerivAt_eq ((he2.sub he1).const_mul (W * w1 / (w1 - w2))) (fun _ => rfl) (by ring)
    have hd2 : HasDerivAt
        (fun s => W * w1 / (w1 - w2) * (-w2 * Real.exp (-w2 * s) + w1 * Real.exp (-w1 * s)))
        (W * w1 / (w1 - w2) * (w2 ^ 2 * Real.exp (-w2 * t) - w1 ^ 2 * Real.exp (-w1 * t))) t :=
      hasDerivAt_eq (((he2.const_mul (-w2)).add (he1.const_mul w1)).const_mul (W * w1 / (w1 - w2)))
        (fun _ => rfl) (by ring)
    refine ⟨hd1, hd2, ?_, ?_, ?_, ?_⟩
    · unfold gliaGreen
      field_simp [ne_of_gt hW, ne_of_gt hw1, hdiff_ne]
      ring
    · unfold gliaGreen; simp
    · simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hdiff_ne]
      ring
    · intro ht
      unfold gliaGreen
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : w1 - w2 < 0 := by linarith
        have h2 : Real.exp (-w2 * t) < Real.exp (-w1 * t) := Real.exp_lt_exp.mpr (by nlinarith)
        exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (mul_pos hW hw1) h1) (by linarith)
      · have h1 : 0 < w1 - w2 := by linarith
        have h2 : Real.exp (-w1 * t) < Real.exp (-w2 * t) := Real.exp_lt_exp.mpr (by nlinarith)
        exact mul_pos (div_pos (mul_pos hW hw1) h1) (by linarith)
  · intro P mu v1 v2 p y0 y1 y2 y3 y4 y5 hP hy0 hylt
    dsimp only
    rcases hP with ⟨hA, _, ha, hb, he0, hr, _, _, _, _, _⟩
    have hrem : 0 < 2 * P.A * P.e0 - P.a * y0 := by
      have := (lt_div_iff₀ ha).mp hylt; linarith
    have harg_pos : 0 < (2 * P.A * P.e0 - P.a * y0) / (P.a * y0) :=
      div_pos hrem (mul_pos ha hy0)
    constructor
    · rintro ⟨hy3, hy4, hy5, heq3d, heq3e, heq3f⟩
      subst hy3; subst hy4; subst hy5
      have hbne : P.b ≠ 0 := ne_of_gt hb
      have hAne : P.A ≠ 0 := ne_of_gt hA
      have hane : P.a ≠ 0 := ne_of_gt ha
      have hy2_eq : y2 = (P.B / P.b) * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) (P.v0 - v1) := by
        have h1 : P.b ^ 2 * y2 = P.B * P.b * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) (P.v0 - v1) := by
          linarith
        calc y2 = P.b ^ 2 * y2 / P.b ^ 2 := by field_simp [hbne]
          _ = P.B * P.b * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) (P.v0 - v1) / P.b ^ 2 := by rw [h1]
          _ = (P.B / P.b) * P.C4 * sigmoidHat P.e0 P.r (P.C3 * y0) (P.v0 - v1) := by field_simp [hbne]
      have hshat_eq : sigmoidHat P.e0 P.r (y1 - y2) (P.v0 + v2 - mu * v1) = P.a * y0 / P.A := by
        have h1 : P.A * P.a * sigmoidHat P.e0 P.r (y1 - y2) (P.v0 + v2 - mu * v1) = P.a ^ 2 * y0 := by
          linarith
        calc sigmoidHat P.e0 P.r (y1 - y2) (P.v0 + v2 - mu * v1)
            = P.A * P.a * sigmoidHat P.e0 P.r (y1 - y2) (P.v0 + v2 - mu * v1) / (P.A * P.a) := by
              field_simp [hAne, hane]
          _ = P.a ^ 2 * y0 / (P.A * P.a) := by rw [h1]
          _ = P.a * y0 / P.A := by field_simp [hAne, hane]
      have hexp_eq :
          Real.exp (P.r * (P.v0 + v2 - mu * v1 - (y1 - y2))) =
            (2 * P.A * P.e0 - P.a * y0) / (P.a * y0) := by
        unfold sigmoidHat sigmoid at hshat_eq
        have hden : 1 + Real.exp (P.r * (P.v0 + v2 - mu * v1 - (y1 - y2))) ≠ 0 :=
          ne_of_gt (by positivity)
        have hcross : 2 * P.e0 * P.A =
            P.a * y0 * (1 + Real.exp (P.r * (P.v0 + v2 - mu * v1 - (y1 - y2)))) := by
          field_simp [hden, hAne] at hshat_eq; linarith
        have hpay : P.a * y0 ≠ 0 := ne_of_gt (mul_pos ha hy0)
        field_simp [hpay]; linarith
      have hy1_eq : y1 = y2 + (P.v0 + v2 - mu * v1) -
          Real.log ((2 * P.A * P.e0 - P.a * y0) / (P.a * y0)) / P.r := by
        have hlog : P.r * (P.v0 + v2 - mu * v1 - (y1 - y2)) =
            Real.log ((2 * P.A * P.e0 - P.a * y0) / (P.a * y0)) := by
          rw [← hexp_eq, Real.log_exp]
        field_simp [ne_of_gt hr]; linarith
      have hp_eq : p = nmmEqF P mu y0 v1 v2 := by
        rw [hshat_eq] at heq3e
        have hterm : P.A * P.a * P.G * (P.a * y0 / P.A) = P.a ^ 2 * P.G * y0 := by
          field_simp [hAne]
        have h1 : P.A * P.a * p =
            P.a ^ 2 * y1 - P.a ^ 2 * P.G * y0 -
              P.A * P.a * P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0 := by linarith
        have hp1 : p = (P.a / P.A) * y1 - (P.a * P.G / P.A) * y0 -
            P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0 := by
          calc p = P.A * P.a * p / (P.A * P.a) := by field_simp [hAne, hane]
            _ = (P.a ^ 2 * y1 - P.a ^ 2 * P.G * y0 -
                  P.A * P.a * P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0) / (P.A * P.a) := by
                rw [h1]
            _ = (P.a / P.A) * y1 - (P.a * P.G / P.A) * y0 -
                  P.C2 * sigmoidHat P.e0 P.r (P.C1 * y0) P.v0 := by field_simp [hAne, hane]
        rw [hp1, hy1_eq, hy2_eq]
        unfold nmmEqF
        field_simp [hAne, hbne, ne_of_gt hr]
        ring
      exact ⟨rfl, rfl, rfl, hy2_eq, hy1_eq, hp_eq⟩
    · rintro ⟨hy3, hy4, hy5, hy2_eq, hy1_eq, hp_eq⟩
      subst hy3; subst hy4; subst hy5
      have hexp_eq :
          Real.exp (P.r * (P.v0 + v2 - mu * v1 - (y1 - y2))) =
            (2 * P.A * P.e0 - P.a * y0) / (P.a * y0) := by
        have harg : P.r * (P.v0 + v2 - mu * v1 - (y1 - y2)) =
            Real.log ((2 * P.A * P.e0 - P.a * y0) / (P.a * y0)) := by
          rw [hy1_eq]; field_simp [ne_of_gt hr]; ring
        rw [harg, Real.exp_log harg_pos]
      have hshat_eq : sigmoidHat P.e0 P.r (y1 - y2) (P.v0 + v2 - mu * v1) = P.a * y0 / P.A := by
        unfold sigmoidHat sigmoid
        rw [hexp_eq]
        have hpay : P.a * y0 ≠ 0 := ne_of_gt (mul_pos ha hy0)
        have hsum : 1 + (2 * P.A * P.e0 - P.a * y0) / (P.a * y0) =
            2 * P.A * P.e0 / (P.a * y0) := by field_simp [hpay]; ring
        rw [hsum]
        field_simp [ne_of_gt hA, ne_of_gt he0, hpay]
      refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
      · rw [hshat_eq]; field_simp [ne_of_gt hA]; ring
      · rw [hshat_eq, hp_eq, hy1_eq, hy2_eq]
        unfold nmmEqF
        field_simp [ne_of_gt hA, ne_of_gt hb, ne_of_gt hr]
        ring
      · rw [hy2_eq]; field_simp [ne_of_gt hb]; ring
  · intro P mu y0 v1 v2 hP hy0 hylt
    dsimp only
    have hderiv : HasDerivAt (fun y => nmmEqF P mu y v1 v2) (nmmDfDy0 P y0 v1) y0 :=
      hasDerivAt_eq
        (hasDerivAt_nmmEqF_pair P hP mu v2 id (fun _ => v1) 1 0 y0 hy0 hylt
          (hasDerivAt_id y0) (hasDerivAt_const y0 v1))
        (fun _ => rfl) (by simp only [id_eq]; ring)
    rcases hP with ⟨hA, _, ha, hb, he0, hr, _, _, _, _, _⟩
    have hrem : 0 < 2 * P.A * P.e0 - P.a * y0 := by
      have := (lt_div_iff₀ ha).mp hylt; linarith
    set sP := P.r * P.a * y0 * (2 * P.A * P.e0 - P.a * y0) / (2 * P.A ^ 2 * P.e0)
    set sPp := sigmoidHatDerivX P.e0 P.r (P.C1 * y0) P.v0
    set sI := sigmoidHatDerivX P.e0 P.r (P.C3 * y0) (P.v0 - v1)
    have hsP_pos : 0 < sP := by positivity
    have htr : Matrix.trace (nmmJacobian P sP sPp sI) = -(4 * P.a + 2 * P.b) := by
      simp [nmmJacobian, nmmDampingBlock, Matrix.trace, Fintype.sum_sum_type, Fin.sum_univ_three]
      ring
    have hdet :
        (nmmJacobian P sP sPp sI).det =
          P.A ^ 2 * P.a ^ 2 * P.b ^ 2 * sP * nmmDfDy0 P y0 v1 := by
      unfold nmmJacobian
      rw [det_fromBlocks_zero_one]
      unfold nmmStiffnessBlock
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]
      simp only [Matrix.cons_val]
      have hsp1 : sPp = 2 * P.e0 * P.r * sigmoid (P.C1 * y0) P.v0 P.r *
          (1 - sigmoid (P.C1 * y0) P.v0 P.r) := rfl
      have hsi1 : sI = 2 * P.e0 * P.r * sigmoid (P.C3 * y0) (P.v0 - v1) P.r *
          (1 - sigmoid (P.C3 * y0) (P.v0 - v1) P.r) := rfl
      have hsp_mul :
          sP * (2 * P.a * P.e0 / (P.r * y0 * (2 * P.A * P.e0 - P.a * y0))) = P.a ^ 2 / P.A ^ 2 := by
        dsimp only [sP]
        field_simp [ne_of_gt hA, ne_of_gt ha, ne_of_gt he0, ne_of_gt hr,
          ne_of_gt hy0, ne_of_gt hrem]
      unfold nmmDfDy0 nmmPsi nmmChi nmmH
      dsimp only
      rw [hsp1, hsi1]
      have hdist :
          P.A ^ 2 * P.a ^ 2 * P.b ^ 2 * sP *
              (2 * P.a * P.e0 / (P.r * y0 * (2 * P.A * P.e0 - P.a * y0)) - P.a * P.G / P.A -
                2 * P.e0 * P.r * P.C1 * P.C2 * sigmoid (P.C1 * y0) P.v0 P.r *
                  (1 - sigmoid (P.C1 * y0) P.v0 P.r) +
                P.a * P.C3 / P.A * 4 * (P.B * P.e0 * P.r * P.C4 / (2 * P.b)) *
                  ((1 - sigmoid (P.C3 * y0) (P.v0 - v1) P.r) *
                    sigmoid (P.C3 * y0) (P.v0 - v1) P.r)) =
            P.A ^ 2 * P.a ^ 2 * P.b ^ 2 *
              (sP * (2 * P.a * P.e0 / (P.r * y0 * (2 * P.A * P.e0 - P.a * y0)))) +
            P.A ^ 2 * P.a ^ 2 * P.b ^ 2 * sP *
              (-(P.a * P.G / P.A) -
                2 * P.e0 * P.r * P.C1 * P.C2 * sigmoid (P.C1 * y0) P.v0 P.r *
                  (1 - sigmoid (P.C1 * y0) P.v0 P.r) +
                P.a * P.C3 / P.A * 4 * (P.B * P.e0 * P.r * P.C4 / (2 * P.b)) *
                  ((1 - sigmoid (P.C3 * y0) (P.v0 - v1) P.r) *
                    sigmoid (P.C3 * y0) (P.v0 - v1) P.r)) := by ring
      rw [hdist, hsp_mul]
      field_simp [ne_of_gt hA, ne_of_gt hb]
      ring
    refine ⟨hderiv, hsP_pos, htr, hdet, ?_⟩
    rw [hdet]
    exact mul_eq_zero_iff_left (ne_of_gt (by positivity : 0 < P.A ^ 2 * P.a ^ 2 * P.b ^ 2 * sP))

/-! ### Astrocytic Compartment Helpers and Proof of Statement 2 -/

private lemma gabaUptake_strictMono {Vae Kae Vne Kne u1 u2 : ℝ}
    (hVae : 0 < Vae) (hKae : 0 < Kae) (hVne : 0 < Vne) (hKne : 0 < Kne)
    (hu1 : 0 ≤ u1) (hlt : u1 < u2) :
    gabaUptake Vae Kae Vne Kne u1 < gabaUptake Vae Kae Vne Kne u2 := by
  unfold gabaUptake michaelisMenten
  have hm1 : u1 / (u1 + Kae) < u2 / (u2 + Kae) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hm2 : u1 / (u1 + Kne) < u2 / (u2 + Kne) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hterm1 := mul_lt_mul_of_pos_left hm1 hVae
  have hterm2 := mul_lt_mul_of_pos_left hm2 hVne
  linarith

private lemma gabaUptake_lt_tot {Vae Kae Vne Kne u : ℝ}
    (hVae : 0 < Vae) (hKae : 0 < Kae) (hVne : 0 < Vne) (hKne : 0 < Kne) (hu : 0 ≤ u) :
    gabaUptake Vae Kae Vne Kne u < Vae + Vne := by
  unfold gabaUptake michaelisMenten
  have h1 : u / (u + Kae) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2 : u / (u + Kne) < 1 := by rw [div_lt_one (by linarith)]; linarith
  nlinarith

private lemma gabaUptake_nonneg {Vae Kae Vne Kne u : ℝ}
    (hVae : 0 < Vae) (hKae : 0 < Kae) (hVne : 0 < Vne) (hKne : 0 < Kne) (hu : 0 ≤ u) :
    0 ≤ gabaUptake Vae Kae Vne Kne u := by
  unfold gabaUptake michaelisMenten
  have h1 : 0 < u + Kae := by linarith
  have h2 : 0 < u + Kne := by linarith
  positivity

private lemma gabaEquilPos_spec {Vae Kae Vne Kne J : ℝ}
    (hKae : 0 < Kae) (hKne : 0 < Kne) (hJ0 : 0 ≤ J) (hJlt : J < Vae + Vne) :
    let uStar := gabaEquilPos Vae Kae Vne Kne J
    0 ≤ uStar ∧ (0 < J → 0 < uStar) ∧ J - gabaUptake Vae Kae Vne Kne uStar = 0 := by
  dsimp only
  unfold gabaEquilPos
  set Aq := Vae + Vne - J
  set Bq := Vae * Kne + Vne * Kae - J * (Kae + Kne)
  set Cq := -(J * Kae * Kne)
  have hAq : 0 < Aq := by linarith
  have hCq_le : Cq ≤ 0 := by
    have : 0 ≤ J * Kae * Kne := by positivity
    linarith
  have hdisc_ge : Bq ^ 2 ≤ Bq ^ 2 - 4 * Aq * Cq := by nlinarith
  have hdisc_nn : 0 ≤ Bq ^ 2 - 4 * Aq * Cq := le_trans (sq_nonneg Bq) hdisc_ge
  have hsqrt_ge : Bq ≤ Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) := by
    have h1 : |Bq| ≤ Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hdisc_ge
    exact le_trans (le_abs_self Bq) h1
  set uStar := (-Bq + Real.sqrt (Bq ^ 2 - 4 * Aq * Cq)) / (2 * Aq)
  have hu_nn : 0 ≤ uStar := div_nonneg (by linarith) (by positivity)
  have hu_pos : 0 < J → 0 < uStar := by
    intro hJpos
    have hCq_neg : Cq < 0 := by
      have : 0 < J * Kae * Kne := by positivity
      linarith
    have hdisc_gt : Bq ^ 2 < Bq ^ 2 - 4 * Aq * Cq := by nlinarith
    have hsqrt_gt : |Bq| < Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg Bq) hdisc_gt
    have : Bq < Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) := lt_of_le_of_lt (le_abs_self Bq) hsqrt_gt
    exact div_pos (by linarith) (by positivity)
  have hpoly : Aq * uStar ^ 2 + Bq * uStar + Cq = 0 := by
    have hsq : Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) ^ 2 = Bq ^ 2 - 4 * Aq * Cq := Real.sq_sqrt hdisc_nn
    calc Aq * uStar ^ 2 + Bq * uStar + Cq
        = (Real.sqrt (Bq ^ 2 - 4 * Aq * Cq) ^ 2 - (Bq ^ 2 - 4 * Aq * Cq)) / (4 * Aq) := by
          dsimp only [uStar]; field_simp [ne_of_gt hAq]; ring
      _ = 0 := by rw [hsq]; ring
  have hroot : J - gabaUptake Vae Kae Vne Kne uStar = 0 := by
    unfold gabaUptake michaelisMenten
    have h1 : uStar + Kae ≠ 0 := ne_of_gt (by linarith)
    have h2 : uStar + Kne ≠ 0 := ne_of_gt (by linarith)
    have hnum : J * (uStar + Kae) * (uStar + Kne) - Vae * uStar * (uStar + Kne) -
        Vne * uStar * (uStar + Kae) = -(Aq * uStar ^ 2 + Bq * uStar + Cq) := by
      dsimp only [Aq, Bq, Cq]; ring
    field_simp [h1, h2]
    linarith
  exact ⟨hu_nn, hu_pos, hroot⟩

private lemma hasDerivAt_gabaUptake (Vae Kae Vne Kne u : ℝ)
    (h1 : u + Kae ≠ 0) (h2 : u + Kne ≠ 0) :
    HasDerivAt (gabaUptake Vae Kae Vne Kne) (gabaUptakeDeriv Vae Kae Vne Kne u) u := by
  have hd1 : HasDerivAt (fun x => michaelisMenten x Kae) (Kae / (u + Kae) ^ 2) u :=
    hasDerivAt_eq ((hasDerivAt_id u).div ((hasDerivAt_id u).add (hasDerivAt_const u Kae)) h1)
      (fun _ => rfl) (by simp only [Pi.add_apply, id_eq]; ring)
  have hd2 : HasDerivAt (fun x => michaelisMenten x Kne) (Kne / (u + Kne) ^ 2) u :=
    hasDerivAt_eq ((hasDerivAt_id u).div ((hasDerivAt_id u).add (hasDerivAt_const u Kne)) h2)
      (fun _ => rfl) (by simp only [Pi.add_apply, id_eq]; ring)
  exact hasDerivAt_eq ((hd1.const_mul Vae).add (hd2.const_mul Vne))
    (fun _ => rfl) (by unfold gabaUptakeDeriv; ring)

theorem solution_astrocytic_compartment_equilibria_and_erratum :
    StatementAstrocyticCompartmentEquilibriaAndErratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro VGae VGne sg rg _ JG hVtot hrg _
    have hex_eq : ∀ u : ℝ, JG - (VGae + VGne) * sigmoid u sg rg = 0 →
        0 < JG ∧ JG < VGae + VGne := by
      intro u hu
      have hs0 := sigmoid_pos u sg rg
      have hs1 := sigmoid_lt_one u sg rg
      have hJ : JG = (VGae + VGne) * sigmoid u sg rg := by linarith
      exact ⟨by rw [hJ]; positivity, by rw [hJ]; nlinarith⟩
    have hstar : 0 < JG → JG < VGae + VGne →
        JG - (VGae + VGne) * sigmoid (gluEquil VGae VGne sg rg JG) sg rg = 0 := by
      intro hJ0 hJlt
      unfold gluEquil sigmoid
      have harg_pos : 0 < (VGae + VGne) / JG - 1 := by
        rw [sub_pos, one_lt_div hJ0]; exact hJlt
      have harg : rg * (sg - (sg - Real.log ((VGae + VGne) / JG - 1) / rg)) =
          Real.log ((VGae + VGne) / JG - 1) := by
        field_simp [ne_of_gt hrg]; ring
      rw [harg, Real.exp_log harg_pos]
      have hden : 1 + ((VGae + VGne) / JG - 1) = (VGae + VGne) / JG := by ring
      rw [hden]
      field_simp [ne_of_gt hVtot, ne_of_gt hJ0]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · constructor
      · rintro ⟨u, hu⟩; exact hex_eq u hu
      · rintro ⟨hJ0, hJlt⟩; exact ⟨gluEquil VGae VGne sg rg JG, hstar hJ0 hJlt⟩
    · intro hJ0 hJlt
      dsimp only
      have hroot := hstar hJ0 hJlt
      refine ⟨hroot, ?_, ?_, ?_⟩
      · intro u hu
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hs := sigmoid_strictMono_x (v := sg) hrg hlt; nlinarith
        · have hs := sigmoid_strictMono_x (v := sg) hrg hgt; nlinarith
      · constructor
        · intro hu_pos
          have hs := sigmoid_strictMono_x (v := sg) hrg hu_pos; nlinarith
        · intro hJ_gt
          by_contra hle
          push Not at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hs := sigmoid_strictMono_x (v := sg) hrg hlt; nlinarith
          · rw [heq] at hroot; linarith
      · have hs0 := sigmoid_pos (gluEquil VGae VGne sg rg JG) sg rg
        have hs1 := sigmoid_lt_one (gluEquil VGae VGne sg rg JG) sg rg
        have : 0 < 1 - sigmoid (gluEquil VGae VGne sg rg JG) sg rg := by linarith
        positivity
    · intro hJge u
      have hs1 := sigmoid_lt_one u sg rg; nlinarith
    · intro hlt; linarith
  · intro Vae Kae Vne Kne J hVae hKae hVne hKne
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨u, hu, hroot⟩
        have h1 := gabaUptake_nonneg hVae hKae hVne hKne hu
        have h2 := gabaUptake_lt_tot hVae hKae hVne hKne hu
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hJ0, hJlt⟩
        have hs := gabaEquilPos_spec hKae hKne hJ0 hJlt
        exact ⟨gabaEquilPos Vae Kae Vne Kne J, hs.1, hs.2.2⟩
    · intro hJ0 hJlt
      dsimp only
      have hs := gabaEquilPos_spec hKae hKne hJ0 hJlt
      set uStar := gabaEquilPos Vae Kae Vne Kne J with huStar_def
      have hroot_star : J - gabaUptake Vae Kae Vne Kne uStar = 0 := hs.2.2
      have huStar_nn : 0 ≤ uStar := hs.1
      refine ⟨huStar_nn, hs.2.1, hroot_star, ?_, ?_, ?_⟩
      · intro u hu hroot
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hm := gabaUptake_strictMono hVae hKae hVne hKne hu hlt; linarith
        · have hm := gabaUptake_strictMono hVae hKae hVne hKne huStar_nn hgt; linarith
      · exact hasDerivAt_gabaUptake Vae Kae Vne Kne uStar
          (ne_of_gt (by linarith)) (ne_of_gt (by linarith))
      · unfold gabaUptakeDeriv
        have h1 : 0 < uStar + Kae := by linarith
        have h2 : 0 < uStar + Kne := by linarith
        positivity
    · intro hJge u hu
      have hlt := gabaUptake_lt_tot hVae hKae hVne hKne hu; linarith
  · dsimp only
    unfold table1Glia table1NMM
    dsimp only
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro u; have hs1 := sigmoid_lt_one u 6 (9 / 10); nlinarith
    · intro u; have hs1 := sigmoid_lt_one u 6 (9 / 10); nlinarith
    · refine ⟨by norm_num, by norm_num, ?_⟩
      unfold gluEquil
      have hrat : ((9 / 2 : ℝ) + 1 / 2) / (268 / 5 / 33 * (1 / 100)) - 1 = 20558 / 67 := by norm_num
      rw [hrat]
      have hexp_step : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
        have hneg : (9 / 10 : ℝ) ≤ (Real.exp (1 / 10 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]
          linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
        have hinv : Real.exp (1 / 10 : ℝ) ≤ (9 / 10 : ℝ)⁻¹ := by
          rw [← inv_inv (Real.exp (1 / 10 : ℝ))]
          exact inv_anti₀ (by norm_num) hneg
        linarith
      have hexp_27_5 : Real.exp (27 / 5 : ℝ) ≤ (10 / 9 : ℝ) ^ (54 : ℕ) := by
        have hsplit : (27 / 5 : ℝ) = (54 : ℕ) * (1 / 10 : ℝ) := by norm_num
        rw [hsplit, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_step 54
      have hexp_lt : Real.exp (27 / 5 : ℝ) < 20558 / 67 :=
        lt_of_le_of_lt hexp_27_5 (by norm_num)
      have hlog_gt : (27 / 5 : ℝ) < Real.log (20558 / 67) := by
        rw [← Real.log_exp (27 / 5 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) hexp_lt
      linarith
    · intro u hu
      have hlt := gabaUptake_lt_tot (Vae := 2) (Kae := 8) (Vne := 5) (Kne := 24)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu
      linarith

/-! ### Proof of Statement 3 (Proposition 3.1 & GABA Uptake Deficiency Chain) -/

theorem solution_prop31_gaba_affine_threshold_and_feedback_bounds :
    StatementProp31GABAAffineThresholdAndFeedbackBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P mu y0 v1 v2; unfold nmmEqQ nmmEqF; ring
  · intro P mu y0 v1 v2 hP
    rcases hP with ⟨hA, _, ha, _, _, _, _, _, _, _, _⟩
    have hslope : 0 < P.a / P.A := div_pos ha hA
    refine ⟨?_, hslope, ?_⟩
    · have h1 := ((hasDerivAt_id v2).const_mul (P.a / P.A)).add
        (hasDerivAt_const v2 (nmmEqQ P mu y0 v1))
      exact hasDerivAt_eq h1 (fun w => by unfold nmmEqQ nmmEqF; simp only [Pi.add_apply, id_eq]; ring)
        (by ring)
    · intro v2' hlt
      rw [show nmmEqF P mu y0 v1 v2 = (P.a / P.A) * v2 + nmmEqQ P mu y0 v1 by
            unfold nmmEqQ nmmEqF; ring,
          show nmmEqF P mu y0 v1 v2' = (P.a / P.A) * v2' + nmmEqQ P mu y0 v1 by
            unfold nmmEqQ nmmEqF; ring]
      nlinarith
  · intro P mu y0 v1 mGam _ _; unfold nmmEqF; ring
  · unfold table1NMM; norm_num
  · intro P mu y0 v1 Vae1 Vae2 Kae Vne Kne J vgam rgam mgam
      hP hVae1 hVae12 hKae hVne hKne hJ0 hJlt hrgam hmgam
    dsimp only
    have hs1 := gabaEquilPos_spec hKae hKne (le_of_lt hJ0) hJlt
    have hs2 := gabaEquilPos_spec hKae hKne (le_of_lt hJ0) (by linarith : J < Vae2 + Vne)
    set u1 := gabaEquilPos Vae1 Kae Vne Kne J
    set u2 := gabaEquilPos Vae2 Kae Vne Kne J
    have hu2_pos : 0 < u2 := hs2.2.1 hJ0
    have hu2_lt_u1 : u2 < u1 := by
      have hup_lt : gabaUptake Vae1 Kae Vne Kne u2 < gabaUptake Vae2 Kae Vne Kne u2 := by
        unfold gabaUptake michaelisMenten
        have hmm : 0 < u2 / (u2 + Kae) := div_pos hu2_pos (by linarith)
        nlinarith
      have hup_eq : gabaUptake Vae1 Kae Vne Kne u1 = gabaUptake Vae2 Kae Vne Kne u2 := by
        linarith [hs1.2.2, hs2.2.2]
      by_contra hle
      push Not at hle
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hm := gabaUptake_strictMono hVae1 hKae hVne hKne hs1.1 hlt; linarith
      · rw [heq] at hup_eq; linarith
    have hs_lt : sigmoid u2 vgam rgam < sigmoid u1 vgam rgam := sigmoid_strictMono_x hrgam hu2_lt_u1
    have hv2_2_pos : 0 < mgam * sigmoid u2 vgam rgam := mul_pos hmgam (sigmoid_pos u2 vgam rgam)
    have hv2_lt : mgam * sigmoid u2 vgam rgam < mgam * sigmoid u1 vgam rgam :=
      mul_lt_mul_of_pos_left hs_lt hmgam
    have hv2_1_lt : mgam * sigmoid u1 vgam rgam < mgam := by
      have := sigmoid_lt_one u1 vgam rgam; nlinarith
    have hslope : 0 < P.a / P.A := div_pos hP.2.2.1 hP.1
    have hf_lt : nmmEqF P mu y0 v1 (mgam * sigmoid u2 vgam rgam) <
        nmmEqF P mu y0 v1 (mgam * sigmoid u1 vgam rgam) := by
      rw [show nmmEqF P mu y0 v1 (mgam * sigmoid u2 vgam rgam) =
            (P.a / P.A) * (mgam * sigmoid u2 vgam rgam) + nmmEqQ P mu y0 v1 by
            unfold nmmEqQ nmmEqF; ring,
          show nmmEqF P mu y0 v1 (mgam * sigmoid u1 vgam rgam) =
            (P.a / P.A) * (mgam * sigmoid u1 vgam rgam) + nmmEqQ P mu y0 v1 by
            unfold nmmEqQ nmmEqF; ring]
      nlinarith
    exact ⟨hu2_pos, hu2_lt_u1, hv2_2_pos, hv2_lt, hv2_1_lt, hf_lt⟩

/-! ### Proof of Statement 4 (Proposition 4.1, Bordered Hessian Cancellation & Errata Audit) -/

private lemma nmmChi_pos (P : NMMParams) (hP : P.Valid) : 0 < nmmChi P := by
  rcases hP with ⟨_, hB, _, hb, he0, hr, _, _, _, hC4, _⟩
  unfold nmmChi; positivity

private lemma critV_props {chi mu : ℝ} (hmu : 0 < mu) (hlt : mu < chi) :
    1 < critVPlus chi mu ∧ 0 < critVMinus chi mu ∧ critVMinus chi mu < 1 ∧
      critVPlus chi mu * critVMinus chi mu = 1 ∧
      mu * critVPlus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVPlus chi mu + mu = 0 ∧
      mu * critVMinus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVMinus chi mu + mu = 0 := by
  set R := chi / mu
  have hR : 1 < R := (one_lt_div hmu).mpr hlt
  have hrad_pos : 0 < R * (R - 1) := mul_pos (by linarith) (by linarith)
  have hsq : Real.sqrt (R * (R - 1)) ^ 2 = R * (R - 1) := Real.sq_sqrt (le_of_lt hrad_pos)
  have hsr_pos : 0 < Real.sqrt (R * (R - 1)) := Real.sqrt_pos.mpr hrad_pos
  have hVp_gt1 : 1 < critVPlus chi mu := by
    unfold critVPlus; dsimp only [R] at hR hsr_pos; linarith
  have hprod : critVPlus chi mu * critVMinus chi mu = 1 := by
    unfold critVPlus critVMinus
    have h1 : (2 * R - 1 + 2 * Real.sqrt (R * (R - 1))) *
        (2 * R - 1 - 2 * Real.sqrt (R * (R - 1))) =
        (2 * R - 1) ^ 2 - 4 * Real.sqrt (R * (R - 1)) ^ 2 := by ring
    dsimp only [R] at h1 hsq; rw [h1, hsq]; ring
  have hVm_pos : 0 < critVMinus chi mu := by
    by_contra hle; push Not at hle
    have : critVPlus chi mu * critVMinus chi mu ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
    linarith
  have hVm_lt1 : critVMinus chi mu < 1 := by
    by_contra hge; push Not at hge
    have : 1 < critVPlus chi mu * critVMinus chi mu := by nlinarith
    linarith
  have hsum : critVPlus chi mu + critVMinus chi mu = 4 * R - 2 := by
    unfold critVPlus critVMinus; dsimp only [R]; ring
  have hquad : ∀ X : ℝ, (X - critVPlus chi mu) * (X - critVMinus chi mu) =
      X ^ 2 + 2 * (1 - 2 * R) * X + 1 := fun X => by linear_combination -X * hsum + hprod
  have hqP : mu * critVPlus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVPlus chi mu + mu = 0 := by
    have h0 := hquad (critVPlus chi mu)
    have h1 : critVPlus chi mu ^ 2 + 2 * (1 - 2 * R) * critVPlus chi mu + 1 = 0 := by
      linarith [show (critVPlus chi mu - critVPlus chi mu) * (critVPlus chi mu - critVMinus chi mu) = 0 by ring]
    have h2 : mu * (critVPlus chi mu ^ 2 + 2 * (1 - 2 * (chi / mu)) * critVPlus chi mu + 1) =
        mu * critVPlus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVPlus chi mu + mu := by
      field_simp [ne_of_gt hmu]
    dsimp only [R] at h1; rw [← h2, h1, mul_zero]
  have hqM : mu * critVMinus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVMinus chi mu + mu = 0 := by
    have h0 := hquad (critVMinus chi mu)
    have h1 : critVMinus chi mu ^ 2 + 2 * (1 - 2 * R) * critVMinus chi mu + 1 = 0 := by
      linarith [show (critVMinus chi mu - critVPlus chi mu) * (critVMinus chi mu - critVMinus chi mu) = 0 by ring]
    have h2 : mu * (critVMinus chi mu ^ 2 + 2 * (1 - 2 * (chi / mu)) * critVMinus chi mu + 1) =
        mu * critVMinus chi mu ^ 2 + 2 * (mu - 2 * chi) * critVMinus chi mu + mu := by
      field_simp [ne_of_gt hmu]
    dsimp only [R] at h1; rw [← h2, h1, mul_zero]
  exact ⟨hVp_gt1, hVm_pos, hVm_lt1, hprod, hqP, hqM⟩

private lemma critV1_pair_props (P : NMMParams) (hP : P.Valid) {mu : ℝ} (y0 : ℝ)
    (hmu : 0 < mu) (hlt : mu < nmmChi P) :
    let Vp := critVPlus (nmmChi P) mu
    let Vm := critVMinus (nmmChi P) mu
    let vs := critV1Star P mu y0
    let vss := critV1StarStar P mu y0
    1 < Vp ∧ 0 < Vm ∧ Vm < 1 ∧ Vp * Vm = 1 ∧
    nmmDgDv1 P mu y0 vs = 0 ∧ nmmDgDv1 P mu y0 vss = 0 ∧
    0 < nmmD2gDv12 P y0 vs ∧ nmmD2gDv12 P y0 vss = -(nmmD2gDv12 P y0 vs) ∧
    vss - vs = 2 * Real.log Vp / P.r ∧ vs < vss ∧
    nmmDfDy0 P y0 vs = nmmDfDy0 P y0 vss := by
  dsimp only
  have hchi_pos := nmmChi_pos P hP
  rcases critV_props hmu hlt with ⟨hVp1, hVm0, hVm1, hprod, hqP, hqM⟩
  rcases hP with ⟨hA, _, ha, _, _, hr, _, _, _, _, _⟩
  set Vp := critVPlus (nmmChi P) mu
  set Vm := critVMinus (nmmChi P) mu
  set vs := critV1Star P mu y0
  set vss := critV1StarStar P mu y0
  have hVm_inv : Vm = Vp⁻¹ := by
    field_simp [ne_of_gt (by linarith : 0 < Vp)]; linarith
  have hexp_s : Real.exp (P.r * (P.v0 - vs - P.C3 * y0)) = Vp := by
    dsimp only [vs]; unfold critV1Star
    have harg : P.r * (P.v0 - (P.v0 - P.C3 * y0 - Real.log Vp / P.r) - P.C3 * y0) =
        Real.log Vp := by field_simp [ne_of_gt hr]; ring
    rw [harg, Real.exp_log (by linarith)]
  have hexp_ss : Real.exp (P.r * (P.v0 - vss - P.C3 * y0)) = Vm := by
    dsimp only [vss]; unfold critV1StarStar
    have harg : P.r * (P.v0 - (P.v0 - P.C3 * y0 - Real.log Vm / P.r) - P.C3 * y0) =
        Real.log Vm := by field_simp [ne_of_gt hr]; ring
    rw [harg, Real.exp_log hVm0]
  have hdg_s : nmmDgDv1 P mu y0 vs = 0 := by
    unfold nmmDgDv1; rw [nmmH_eq_X, hexp_s]
    have h1 : (1 + Vp) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [ne_of_gt hA, h1]
    linear_combination -P.a * hqP
  have hdg_ss : nmmDgDv1 P mu y0 vss = 0 := by
    unfold nmmDgDv1; rw [nmmH_eq_X, hexp_ss]
    have h1 : (1 + Vm) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    field_simp [ne_of_gt hA, h1]
    linear_combination -P.a * hqM
  have hgvv_s_pos : 0 < nmmD2gDv12 P y0 vs := by
    unfold nmmD2gDv12; rw [hexp_s]
    have : 0 < Vp - 1 := by linarith
    positivity
  have hgvv_ss_eq : nmmD2gDv12 P y0 vss = -(nmmD2gDv12 P y0 vs) := by
    unfold nmmD2gDv12; rw [hexp_s, hexp_ss, hVm_inv]
    have hVp_ne : Vp ≠ 0 := ne_of_gt (by linarith)
    have h1p_ne : 1 + Vp ≠ 0 := ne_of_gt (by positivity)
    have h1i_ne : 1 + Vp⁻¹ ≠ 0 := ne_of_gt (by positivity)
    field_simp [hVp_ne, h1p_ne, h1i_ne]
    ring
  have hgap : vss - vs = 2 * Real.log Vp / P.r := by
    dsimp only [vs, vss]; unfold critV1Star critV1StarStar
    rw [show critVMinus (nmmChi P) mu = (critVPlus (nmmChi P) mu)⁻¹ from hVm_inv, Real.log_inv]
    dsimp only [Vp]
    ring
  have hlt_v : vs < vss := by
    have : 0 < 2 * Real.log Vp / P.r := div_pos (mul_pos (by norm_num) (Real.log_pos hVp1)) hr
    linarith
  have hH_eq : nmmH P y0 vs = nmmH P y0 vss := by
    rw [nmmH_eq_X, nmmH_eq_X, hexp_s, hexp_ss, hVm_inv]
    have hVp_ne : Vp ≠ 0 := ne_of_gt (by linarith)
    have h1p_ne : 1 + Vp ≠ 0 := ne_of_gt (by positivity)
    have h1i_ne : 1 + Vp⁻¹ ≠ 0 := ne_of_gt (by positivity)
    field_simp [hVp_ne, h1p_ne, h1i_ne]
    ring
  have hDf_eq : nmmDfDy0 P y0 vs = nmmDfDy0 P y0 vss := by
    unfold nmmDfDy0; rw [hH_eq]
  exact ⟨hVp1, hVm0, hVm1, hprod, hdg_s, hdg_ss, hgvv_s_pos, hgvv_ss_eq, hgap, hlt_v, hDf_eq⟩

private lemma borderedHessian_det_eq (gyy gvy gvv : ℝ) :
    (borderedHessian gyy gvy gvv).det = -gyy * (gyy * gvv - gvy ^ 2) := by
  unfold borderedHessian
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, Matrix.cons_val]
  ring

theorem solution_prop41_critical_points_and_bordered_hessian_cancellation :
    StatementProp41CriticalPointsAndBorderedHessianCancellation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro P mu y0 v1 v2 hP hy0 hylt
    refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
    · exact hasDerivAt_eq
        (hasDerivAt_nmmEqF_pair P hP mu v2 (fun _ => y0) id 0 1 v1 hy0 hylt
          (hasDerivAt_const v1 y0) (hasDerivAt_id v1))
        (fun _ => rfl) (by simp only [id_eq]; ring)
    · have hH := hasDerivAt_nmmH_pair P (fun _ => y0) id 0 1 v1
        (hasDerivAt_const v1 y0) (hasDerivAt_id v1)
      exact hasDerivAt_eq (((hH.const_mul (4 * nmmChi P)).sub (hasDerivAt_const v1 mu)).const_mul
        (P.a / P.A)) (fun _ => rfl) (by unfold nmmD2gDv12; simp only [id_eq]; ring)
    · exact hasDerivAt_eq
        (hasDerivAt_nmmDfDy0_pair P hP (fun _ => y0) id 0 1 v1 hy0 hylt
          (hasDerivAt_const v1 y0) (hasDerivAt_id v1))
        (fun _ => rfl) (by simp only [id_eq]; ring)
    · exact hasDerivAt_eq
        (hasDerivAt_nmmDfDy0_pair P hP id (fun _ => v1) 1 0 y0 hy0 hylt
          (hasDerivAt_id y0) (hasDerivAt_const y0 v1))
        (fun _ => rfl) (by simp only [id_eq]; ring)
  · intro P mu y0 v1 hP
    dsimp only
    rcases hP with ⟨hA, _, ha, _, _, _, _, _, _, _, _⟩
    set X := Real.exp (P.r * (P.v0 - v1 - P.C3 * y0))
    have hX_pos : 0 < X := Real.exp_pos _
    have h1X_ne : (1 + X) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    have hslope_ne : P.a / P.A ≠ 0 := ne_of_gt (div_pos ha hA)
    have hrew : nmmDgDv1 P mu y0 v1 =
        -(P.a / P.A) * (mu * X ^ 2 + 2 * (mu - 2 * nmmChi P) * X + mu) / (1 + X) ^ 2 := by
      unfold nmmDgDv1; rw [nmmH_eq_X]; dsimp only [X]; field_simp [h1X_ne]; ring
    rw [hrew, div_eq_zero_iff]
    constructor
    · rintro (hnum | hden)
      · exact (mul_eq_zero_iff_left (neg_ne_zero.mpr hslope_ne)).mp hnum
      · exact absurd hden h1X_ne
    · intro hq; left; rw [hq, mul_zero]
  · intro P mu y0 hP hmu hlt
    exact critV1_pair_props P hP y0 hmu hlt
  · intro P y0 hP
    have hchi_pos := nmmChi_pos P hP
    rcases hP with ⟨hA, _, ha, _, _, _, _, _, _, _, _⟩
    constructor
    · unfold nmmDgDv1; rw [nmmH_eq_X]
      have h0 : P.v0 - (P.v0 - P.C3 * y0) - P.C3 * y0 = 0 := by ring
      rw [h0, mul_zero, Real.exp_zero]; ring
    · intro mu v1 hge
      unfold nmmDgDv1
      have hH_le : nmmH P y0 v1 ≤ 1 / 4 := by
        unfold nmmH; nlinarith [sq_nonneg (sigmoid (P.C3 * y0) (P.v0 - v1) P.r - 1 / 2)]
      have hslope : 0 < P.a / P.A := div_pos ha hA
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hslope) (by nlinarith)
  · intro P mu v2 a0 b0 y y' hP hge hab hbranch
    have hchi_pos := nmmChi_pos P hP
    have hslope : 0 < P.a / P.A := div_pos hP.2.2.1 hP.1
    set pSNIC := fun v1 => nmmEqF P mu (y v1) v1 v2
    have hp_deriv : ∀ v1 ∈ Set.Ioo a0 b0, HasDerivAt pSNIC (nmmDgDv1 P mu (y v1) v1) v1 := by
      intro v1 hv1
      rcases hbranch v1 hv1 with ⟨hy0, hylt, hyd, hfy, _⟩
      exact hasDerivAt_eq
        (hasDerivAt_nmmEqF_pair P hP mu v2 y id (y' v1) 1 v1 hy0 hylt hyd (hasDerivAt_id v1))
        (fun _ => rfl) (by simp only [id_eq]; rw [hfy]; ring)
    have hp_nonpos : ∀ v1 ∈ Set.Ioo a0 b0, nmmDgDv1 P mu (y v1) v1 ≤ 0 := by
      intro v1 _
      unfold nmmDgDv1
      have hH_le : nmmH P (y v1) v1 ≤ 1 / 4 := by
        unfold nmmH; nlinarith [sq_nonneg (sigmoid (P.C3 * y v1) (P.v0 - v1) P.r - 1 / 2)]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hslope) (by nlinarith)
    have hanti : AntitoneOn pSNIC (Set.Ioo a0 b0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioo a0 b0)
      · exact fun v1 hv1 => (hp_deriv v1 hv1).continuousAt.continuousWithinAt
      · intro v1 hv1; rw [interior_Ioo] at hv1
        exact (hp_deriv v1 hv1).differentiableAt.differentiableWithinAt
      · intro v1 hv1; rw [interior_Ioo] at hv1
        rw [(hp_deriv v1 hv1).deriv]; exact hp_nonpos v1 hv1
    intro u hu w hw huw
    have hle : pSNIC w ≤ pSNIC u := hanti hu hw (le_of_lt huw)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      set t0 := (u + w) / 2
      have ht0_uw : t0 ∈ Set.Ioo u w := ⟨by dsimp only [t0]; linarith, by dsimp only [t0]; linarith⟩
      have hsub_uw : Set.Ioo u w ⊆ Set.Ioo a0 b0 :=
        fun t ht => ⟨lt_trans hu.1 ht.1, lt_trans ht.2 hw.2⟩
      have hconst : ∀ t ∈ Set.Ioo u w, pSNIC t = pSNIC t0 := by
        intro t ht
        have h1 : pSNIC t ≤ pSNIC u := hanti hu (hsub_uw ht) (le_of_lt ht.1)
        have h2 : pSNIC w ≤ pSNIC t := hanti (hsub_uw ht) hw (le_of_lt ht.2)
        have h3 : pSNIC t0 ≤ pSNIC u := hanti hu (hsub_uw ht0_uw) (le_of_lt ht0_uw.1)
        have h4 : pSNIC w ≤ pSNIC t0 := hanti (hsub_uw ht0_uw) hw (le_of_lt ht0_uw.2)
        linarith
      have hdg_zero : ∀ t ∈ Set.Ioo u w, nmmDgDv1 P mu (y t) t = 0 := by
        intro t ht
        have heq_ev : pSNIC =ᶠ[nhds t] fun _ => pSNIC t0 :=
          Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hconst
        have hd0 : HasDerivAt pSNIC 0 t :=
          (hasDerivAt_const t (pSNIC t0)).congr_of_eventuallyEq heq_ev
        exact (hp_deriv t (hsub_uw ht)).unique hd0
      have hsum_v0 : ∀ t ∈ Set.Ioo u w, t + P.C3 * y t = P.v0 := by
        intro t ht
        have hz := hdg_zero t ht
        unfold nmmDgDv1 at hz
        have hbr : 4 * nmmChi P * nmmH P (y t) t - mu = 0 :=
          (mul_eq_zero_iff_left (ne_of_gt hslope)).mp hz
        have hH_le : nmmH P (y t) t ≤ 1 / 4 := by
          unfold nmmH; nlinarith [sq_nonneg (sigmoid (P.C3 * y t) (P.v0 - t) P.r - 1 / 2)]
        have hH_eq : nmmH P (y t) t = 1 / 4 := by
          have h4le : 4 * nmmChi P * nmmH P (y t) t ≤ nmmChi P := by nlinarith
          have h4eq : 4 * nmmChi P * nmmH P (y t) t = nmmChi P := by linarith
          nlinarith
        unfold nmmH at hH_eq
        set s := sigmoid (P.C3 * y t) (P.v0 - t) P.r
        have hs_half : s = 1 / 2 := by nlinarith [sq_nonneg (s - 1 / 2)]
        dsimp only [s] at hs_half
        unfold sigmoid at hs_half
        have hden : 1 + Real.exp (P.r * (P.v0 - t - P.C3 * y t)) ≠ 0 := ne_of_gt (by positivity)
        have hexp1 : Real.exp (P.r * (P.v0 - t - P.C3 * y t)) = 1 := by
          field_simp [hden] at hs_half; linarith
        have harg0 : P.r * (P.v0 - t - P.C3 * y t) = 0 := by
          have := congrArg Real.log hexp1; simpa using this
        have h0 : P.v0 - t - P.C3 * y t = 0 :=
          (mul_eq_zero_iff_left (ne_of_gt hP.2.2.2.2.2.1)).mp harg0
        linarith
      rcases hbranch t0 (hsub_uw ht0_uw) with ⟨hy0, hylt, hyd, _, hgyy_neg⟩
      have hlin_ev : (fun t => t + P.C3 * y t) =ᶠ[nhds t0] fun _ => P.v0 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht0_uw.1 ht0_uw.2) hsum_v0
      have hlin_d1 : HasDerivAt (fun t => t + P.C3 * y t) (1 + P.C3 * y' t0) t0 :=
        hasDerivAt_eq ((hasDerivAt_id t0).add (hyd.const_mul P.C3)) (fun _ => rfl) rfl
      have hlin_d0 : HasDerivAt (fun t => t + P.C3 * y t) 0 t0 :=
        (hasDerivAt_const t0 P.v0).congr_of_eventuallyEq hlin_ev
      have h1C3 : 1 + P.C3 * y' t0 = 0 := hlin_d1.unique hlin_d0
      have hdf_ev : (fun t => nmmDfDy0 P (y t) t) =ᶠ[nhds t0] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht0_uw.1 ht0_uw.2)
          (fun t ht => (hbranch t (hsub_uw ht)).2.2.2.1)
      have hdf_d1 : HasDerivAt (fun t => nmmDfDy0 P (y t) t)
          (nmmD2gDy02 P (y t0) t0 * y' t0 + nmmD2gDv1Dy0 P (y t0) t0) t0 :=
        hasDerivAt_eq
          (hasDerivAt_nmmDfDy0_pair P hP y id (y' t0) 1 t0 hy0 hylt hyd (hasDerivAt_id t0))
          (fun _ => rfl) (by simp only [id_eq]; ring)
      have hdf_d0 : HasDerivAt (fun t => nmmDfDy0 P (y t) t) 0 t0 :=
        (hasDerivAt_const t0 (0 : ℝ)).congr_of_eventuallyEq hdf_ev
      have himpl : nmmD2gDy02 P (y t0) t0 * y' t0 + nmmD2gDv1Dy0 P (y t0) t0 = 0 :=
        hdf_d1.unique hdf_d0
      have hgvv0 : nmmD2gDv12 P (y t0) t0 = 0 := by
        unfold nmmD2gDv12
        have h0 : P.v0 - t0 - P.C3 * y t0 = 0 := by linarith [hsum_v0 t0 ht0_uw]
        rw [h0, mul_zero, Real.exp_zero]; ring
      have hgvy0 : nmmD2gDv1Dy0 P (y t0) t0 = 0 := by unfold nmmD2gDv1Dy0; rw [hgvv0, mul_zero]
      rw [hgvy0, add_zero] at himpl
      have hy'0 : y' t0 = 0 := (mul_eq_zero_iff_left (ne_of_lt hgyy_neg)).mp himpl
      rw [hy'0, mul_zero, add_zero] at h1C3
      exact one_ne_zero h1C3
  · intro P y0 v1
    dsimp only
    have hdet := borderedHessian_det_eq (nmmD2gDy02 P y0 v1) (nmmD2gDv1Dy0 P y0 v1) (nmmD2gDv12 P y0 v1)
    have hcancel :
        nmmD2gDy02 P y0 v1 * nmmD2gDv12 P y0 v1 - nmmD2gDv1Dy0 P y0 v1 ^ 2 =
          nmmPsiDeriv P y0 * nmmD2gDv12 P y0 v1 := by
      unfold nmmD2gDy02 nmmD2gDv1Dy0; ring
    refine ⟨hdet, hcancel, ?_⟩
    rw [hdet, hcancel]; ring
  · intro P mu y0 hP hmu hlt
    dsimp only
    intro hDf_s hgyy_s
    set vs := critV1Star P mu y0
    set vss := critV1StarStar P mu y0
    rcases critV1_pair_props P hP y0 hmu hlt with
      ⟨_, _, _, _, _, _, hgvv_s_pos, hgvv_ss_eq, _, _, hDf_eq⟩
    have hgvv_ss_neg : nmmD2gDv12 P y0 vss < 0 := by linarith
    have hpsip_neg : nmmPsiDeriv P y0 < 0 := by
      unfold nmmD2gDy02 at hgyy_s
      have : 0 ≤ P.C3 ^ 2 * nmmD2gDv12 P y0 vs := by positivity
      linarith
    have hgyy_ss_neg : nmmD2gDy02 P y0 vss < 0 := by
      unfold nmmD2gDy02
      have : P.C3 ^ 2 * nmmD2gDv12 P y0 vss ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_lt hgvv_ss_neg)
      linarith
    have hDf_ss : nmmDfDy0 P y0 vss = 0 := by linarith
    have hdet_eq : ∀ v1 : ℝ,
        (borderedHessian (nmmD2gDy02 P y0 v1) (nmmD2gDv1Dy0 P y0 v1) (nmmD2gDv12 P y0 v1)).det =
          -(nmmD2gDy02 P y0 v1) * nmmPsiDeriv P y0 * nmmD2gDv12 P y0 v1 := by
      intro v1
      rw [borderedHessian_det_eq]
      unfold nmmD2gDy02 nmmD2gDv1Dy0; ring
    refine ⟨hpsip_neg, ?_, ?_, hDf_ss, hgyy_ss_neg, ?_, ?_⟩
    · rw [hdet_eq vs]
      have h1 : 0 < -(nmmD2gDy02 P y0 vs) := by linarith
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hpsip_neg) hgvv_s_pos
    · exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hpsip_neg hgvv_s_pos) hgyy_s
    · rw [hdet_eq vss]
      have h1 : 0 < -(nmmD2gDy02 P y0 vss) := by linarith
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg h1 hpsip_neg) hgvv_ss_neg
    · exact div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hpsip_neg hgvv_ss_neg) hgyy_ss_neg
  · dsimp only
    have hvalid : counterexNMM.Valid := by unfold counterexNMM NMMParams.Valid; norm_num
    have hchi : nmmChi counterexNMM = 9 := by unfold nmmChi counterexNMM; norm_num
    have hVm : critVMinus 9 8 = 1 / 2 := by
      unfold critVMinus
      have hsq : Real.sqrt ((9 / 8 : ℝ) * (9 / 8 - 1)) = 3 / 8 := by
        rw [show (9 / 8 : ℝ) * (9 / 8 - 1) = (3 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hvss : critV1StarStar counterexNMM 8 (3 / 2) = 4 + Real.log 2 := by
      unfold critV1StarStar; rw [hchi, hVm]; unfold counterexNMM; dsimp only
      rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]; ring
    have hexp3 : Real.exp (counterexNMM.r * (counterexNMM.v0 - (4 + Real.log 2) -
        counterexNMM.C3 * (3 / 2))) = 1 / 2 := by
      unfold counterexNMM; dsimp only
      have harg : (1 : ℝ) * (10 - (4 + Real.log 2) - 4 * (3 / 2)) = -Real.log 2 := by ring
      rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hexp1 : Real.exp (counterexNMM.r * (counterexNMM.v0 - counterexNMM.C1 * (3 / 2))) = 1 := by
      unfold counterexNMM; dsimp only
      rw [show (1 : ℝ) * (10 - 20 / 3 * (3 / 2)) = 0 by norm_num, Real.exp_zero]
    have hH_val : nmmH counterexNMM (3 / 2) (4 + Real.log 2) = 2 / 9 := by
      rw [nmmH_eq_X, hexp3]; norm_num
    have hs1_val : sigmoid (counterexNMM.C1 * (3 / 2)) counterexNMM.v0 counterexNMM.r = 1 / 2 := by
      unfold sigmoid; rw [hexp1]; norm_num
    have hDf : nmmDfDy0 counterexNMM (3 / 2) (4 + Real.log 2) = 0 := by
      unfold nmmDfDy0 nmmPsi; rw [hchi, hH_val, hs1_val]; unfold counterexNMM; dsimp only; norm_num
    have hDg : nmmDgDv1 counterexNMM 8 (3 / 2) (4 + Real.log 2) = 0 := by
      unfold nmmDgDv1; rw [hchi, hH_val]; unfold counterexNMM; dsimp only; norm_num
    have hgvv : nmmD2gDv12 counterexNMM (3 / 2) (4 + Real.log 2) = -(8 / 3) := by
      unfold nmmD2gDv12; rw [hchi, hexp3]; unfold counterexNMM; dsimp only; norm_num
    have hpsip : nmmPsiDeriv counterexNMM (3 / 2) = 32 / 9 := by
      unfold nmmPsiDeriv; rw [hexp1]; unfold counterexNMM; dsimp only; norm_num
    have hgyy : nmmD2gDy02 counterexNMM (3 / 2) (4 + Real.log 2) = -(352 / 9) := by
      unfold nmmD2gDy02; rw [hpsip, hgvv]; unfold counterexNMM; dsimp only; norm_num
    have hgvy : nmmD2gDv1Dy0 counterexNMM (3 / 2) (4 + Real.log 2) = -(32 / 3) := by
      unfold nmmD2gDv1Dy0; rw [hgvv]; unfold counterexNMM; dsimp only; norm_num
    refine ⟨hvalid, by norm_num, by unfold counterexNMM; norm_num, by norm_num,
      by rw [hchi]; norm_num, hvss, ?_, ?_, ?_, hpsip, ?_, ?_, ?_⟩
    · rw [hvss]; exact hDf
    · rw [hvss]; exact hDg
    · rw [hvss]; exact hgvv
    · rw [hvss]; exact hgyy
    · rw [hvss, hgyy, hgvy, hgvv, borderedHessian_det_eq]; norm_num
    · rw [hvss, hpsip, hgvv, hgyy]; norm_num

/-! ### Proof of Statement 5 (Glutamate Three-Regime Trichotomy & `h`-Monotonicity Erratum) -/

private lemma hasDerivAt_nmmH_v1 (P : NMMParams) (y0 v1 : ℝ) :
    HasDerivAt (nmmH P y0)
      (P.r * Real.exp (P.r * (P.v0 - v1 - P.C3 * y0)) *
        (Real.exp (P.r * (P.v0 - v1 - P.C3 * y0)) - 1) /
        (1 + Real.exp (P.r * (P.v0 - v1 - P.C3 * y0))) ^ 3) v1 :=
  hasDerivAt_eq
    (hasDerivAt_nmmH_pair P (fun _ => y0) id 0 1 v1 (hasDerivAt_const v1 y0) (hasDerivAt_id v1))
    (fun _ => rfl) (by simp only [id_eq]; ring)

private lemma nmmH_unimodal (P : NMMParams) (hP : P.Valid) (y0 : ℝ) :
    StrictMonoOn (nmmH P y0) (Set.Iic (P.v0 - P.C3 * y0)) ∧
    StrictAntiOn (nmmH P y0) (Set.Ici (P.v0 - P.C3 * y0)) := by
  have hr : 0 < P.r := hP.2.2.2.2.2.1
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Iic (P.v0 - P.C3 * y0))
    · exact fun v _ => (hasDerivAt_nmmH_v1 P y0 v).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Iic] at hv
      rw [(hasDerivAt_nmmH_v1 P y0 v).deriv]
      have harg_pos : 0 < P.r * (P.v0 - v - P.C3 * y0) := mul_pos hr (by linarith [Set.mem_Iio.mp hv])
      have hX_gt1 : 1 < Real.exp (P.r * (P.v0 - v - P.C3 * y0)) := Real.one_lt_exp_iff.mpr harg_pos
      have hX_sub : 0 < Real.exp (P.r * (P.v0 - v - P.C3 * y0)) - 1 := by linarith
      positivity
  · apply strictAntiOn_of_deriv_neg (convex_Ici (P.v0 - P.C3 * y0))
    · exact fun v _ => (hasDerivAt_nmmH_v1 P y0 v).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ici] at hv
      rw [(hasDerivAt_nmmH_v1 P y0 v).deriv]
      have harg_neg : P.r * (P.v0 - v - P.C3 * y0) < 0 :=
        mul_neg_of_pos_of_neg hr (by linarith [Set.mem_Ioi.mp hv])
      have hX_lt1 : Real.exp (P.r * (P.v0 - v - P.C3 * y0)) < 1 := Real.exp_lt_one_iff.mpr harg_neg
      have hnum_neg : P.r * Real.exp (P.r * (P.v0 - v - P.C3 * y0)) *
          (Real.exp (P.r * (P.v0 - v - P.C3 * y0)) - 1) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hr (Real.exp_pos _)) (by linarith)
      exact div_neg_of_neg_of_pos hnum_neg (by positivity)

theorem solution_glutamate_regime_trichotomy_and_monotonicity_erratum :
    StatementGlutamateRegimeTrichotomyAndMonotonicityErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P y0 hP
    dsimp only
    have hu := nmmH_unimodal P hP y0
    refine ⟨hu.1, hu.2, ?_, ?_⟩
    · rw [nmmH_eq_X]
      have h0 : P.v0 - (P.v0 - P.C3 * y0) - P.C3 * y0 = 0 := by ring
      rw [h0, mul_zero, Real.exp_zero]; norm_num
    · intro v1; unfold nmmH
      nlinarith [sq_nonneg (sigmoid (P.C3 * y0) (P.v0 - v1) P.r - 1 / 2)]
  · intro P y0 mGI hP hmGI
    have hu := nmmH_unimodal P hP y0
    constructor
    · intro hmono
      by_contra hlt; push Not at hlt
      set peak := P.v0 - P.C3 * y0
      have hpk_lt : peak < mGI := by linarith
      by_cases hpk0 : peak < 0
      · have h1 := hu.2 (le_of_lt hpk0) (le_of_lt hpk_lt) hmGI
        have h2 := hmono ⟨le_refl 0, le_of_lt hmGI⟩ ⟨le_of_lt hmGI, le_refl mGI⟩ hmGI
        linarith
      · push Not at hpk0
        have h1 := hu.2 (le_refl peak) (le_of_lt hpk_lt) hpk_lt
        have h2 := hmono ⟨hpk0, le_of_lt hpk_lt⟩ ⟨le_of_lt hmGI, le_refl mGI⟩ hpk_lt
        linarith
    · intro hle
      have hle' : mGI ≤ P.v0 - P.C3 * y0 := by linarith
      exact hu.1.mono (fun _ hv => le_trans hv.2 hle')
  · dsimp only
    have hvalid : table1NMM.Valid := by unfold table1NMM NMMParams.Valid; norm_num
    have hu := nmmH_unimodal table1NMM hvalid (31 / 200)
    have hpeak : table1NMM.v0 - table1NMM.C3 * (31 / 200) = 123 / 160 := by
      unfold table1NMM; norm_num
    refine ⟨by norm_num, by unfold table1NMM; norm_num, by norm_num, by norm_num,
      by unfold table1Glia; norm_num, ?_⟩
    exact hu.2 (by rw [hpeak]; norm_num) (by rw [hpeak]; norm_num) (by norm_num)
  · intro P mu y0 mGI hP hmGI hmu hlt hC3
    dsimp only
    have hchi_pos := nmmChi_pos P hP
    have h4chi_pos : 0 < 4 * nmmChi P := by positivity
    rcases critV_props hmu hlt with ⟨hVp1, _, _, _, hqP, _⟩
    have hr : 0 < P.r := hP.2.2.2.2.2.1
    have hu := nmmH_unimodal P hP y0
    set peak := P.v0 - P.C3 * y0
    set vs := critV1Star P mu y0
    set I1 := 4 * nmmChi P * nmmH P y0 0
    set I2 := 4 * nmmChi P * nmmH P y0 mGI
    have h0_mem : (0 : ℝ) ∈ Set.Iic peak := show (0 : ℝ) ≤ P.v0 - P.C3 * y0 by linarith
    have hm_mem : mGI ∈ Set.Iic peak := show mGI ≤ P.v0 - P.C3 * y0 by linarith
    have hvs_lt_peak : vs < peak := by
      dsimp only [vs, peak]; unfold critV1Star
      have : 0 < Real.log (critVPlus (nmmChi P) mu) / P.r := div_pos (Real.log_pos hVp1) hr
      linarith
    have hvs_mem : vs ∈ Set.Iic peak := le_of_lt hvs_lt_peak
    have hH_vs : 4 * nmmChi P * nmmH P y0 vs = mu := by
      rw [nmmH_eq_X]
      have hexp_s : Real.exp (P.r * (P.v0 - vs - P.C3 * y0)) = critVPlus (nmmChi P) mu := by
        dsimp only [vs]; unfold critV1Star
        have harg : P.r * (P.v0 - (P.v0 - P.C3 * y0 - Real.log (critVPlus (nmmChi P) mu) / P.r) -
            P.C3 * y0) = Real.log (critVPlus (nmmChi P) mu) := by field_simp [ne_of_gt hr]; ring
        rw [harg, Real.exp_log (by linarith)]
      rw [hexp_s]
      have h1 : (1 + critVPlus (nmmChi P) mu) ^ 2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [h1]
      linear_combination -hqP
    have hI1_pos : 0 < I1 := by
      dsimp only [I1]; unfold nmmH
      have hs0 := sigmoid_pos (P.C3 * y0) (P.v0 - 0) P.r
      have hs1 := sigmoid_lt_one (P.C3 * y0) (P.v0 - 0) P.r
      have : 0 < 1 - sigmoid (P.C3 * y0) (P.v0 - 0) P.r := by linarith
      positivity
    have hI1_lt_I2 : I1 < I2 := mul_lt_mul_of_pos_left (hu.1 h0_mem hm_mem hmGI) h4chi_pos
    have hI2_le : I2 ≤ nmmChi P := by
      dsimp only [I2]
      have hH_le : nmmH P y0 mGI ≤ 1 / 4 := by
        unfold nmmH; nlinarith [sq_nonneg (sigmoid (P.C3 * y0) (P.v0 - mGI) P.r - 1 / 2)]
      nlinarith
    have hlt_iff : ∀ u v : ℝ, u ∈ Set.Iic peak → v ∈ Set.Iic peak →
        (u < v ↔ 4 * nmmChi P * nmmH P y0 u < 4 * nmmChi P * nmmH P y0 v) := by
      intro u v hu_m hv_m
      constructor
      · intro huv; exact mul_lt_mul_of_pos_left (hu.1 hu_m hv_m huv) h4chi_pos
      · intro hfv
        by_contra hle; push Not at hle
        rcases lt_or_eq_of_le hle with hvu | heq
        · have := mul_lt_mul_of_pos_left (hu.1 hv_m hu_m hvu) h4chi_pos; linarith
        · rw [heq] at hfv; linarith
    have hle_iff : ∀ u v : ℝ, u ∈ Set.Iic peak → v ∈ Set.Iic peak →
        (u ≤ v ↔ 4 * nmmChi P * nmmH P y0 u ≤ 4 * nmmChi P * nmmH P y0 v) := by
      intro u v hu_m hv_m
      constructor
      · intro huv
        rcases lt_or_eq_of_le huv with hlt' | heq
        · exact le_of_lt ((hlt_iff u v hu_m hv_m).mp hlt')
        · rw [heq]
      · intro hfv
        by_contra hgt; push Not at hgt
        have := (hlt_iff v u hv_m hu_m).mp hgt; linarith
    refine ⟨hI1_pos, hI1_lt_I2, hI2_le, ?_, ?_, ?_⟩
    · rw [hle_iff 0 vs h0_mem hvs_mem, hle_iff vs mGI hvs_mem hm_mem, hH_vs]
    · rw [hlt_iff vs 0 hvs_mem h0_mem, hH_vs]
    · rw [hlt_iff mGI vs hm_mem hvs_mem, hH_vs]
  · intro P mu v2 mGI y y' hP hmGI hbranch
    dsimp only
    have hchi_pos := nmmChi_pos P hP
    have hslope : 0 < P.a / P.A := div_pos hP.2.2.1 hP.1
    have hr : 0 < P.r := hP.2.2.2.2.2.1
    have hC3_pos : 0 < P.C3 := hP.2.2.2.2.2.2.2.2.1
    set M := fun v1 => 4 * nmmChi P * nmmH P (y v1) v1
    set pSNIC := fun v1 => nmmEqF P mu (y v1) v1 v2
    have hM_deriv : ∀ v1 ∈ Set.Icc 0 mGI,
        HasDerivAt M
          (4 * nmmChi P *
            (P.r * Real.exp (P.r * (P.v0 - v1 - P.C3 * y v1)) *
              (Real.exp (P.r * (P.v0 - v1 - P.C3 * y v1)) - 1) /
              (1 + Real.exp (P.r * (P.v0 - v1 - P.C3 * y v1))) ^ 3 *
              (P.C3 * y' v1 + 1))) v1 := by
      intro v1 hv1
      rcases hbranch v1 hv1 with ⟨_, _, hyd, _, _, _⟩
      exact hasDerivAt_eq
        ((hasDerivAt_nmmH_pair P y id (y' v1) 1 v1 hyd (hasDerivAt_id v1)).const_mul (4 * nmmChi P))
        (fun _ => rfl) rfl
    have hM_pos_deriv : ∀ v1 ∈ Set.Ioo 0 mGI, 0 < deriv M v1 := by
      intro v1 hv1
      have hv1_icc : v1 ∈ Set.Icc 0 mGI := ⟨le_of_lt hv1.1, le_of_lt hv1.2⟩
      rcases hbranch v1 hv1_icc with ⟨hy0, hylt, hyd, _, hgyy_neg, hsub_lt⟩
      have hdf_ev : (fun w => nmmDfDy0 P (y w) w) =ᶠ[nhds v1] fun _ => 0 :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hv1.1 hv1.2)
          (fun w hw => (hbranch w ⟨le_of_lt hw.1, le_of_lt hw.2⟩).2.2.2.1)
      have hdf_d1 : HasDerivAt (fun w => nmmDfDy0 P (y w) w)
          (nmmD2gDy02 P (y v1) v1 * y' v1 + nmmD2gDv1Dy0 P (y v1) v1) v1 :=
        hasDerivAt_eq
          (hasDerivAt_nmmDfDy0_pair P hP y id (y' v1) 1 v1 hy0 hylt hyd (hasDerivAt_id v1))
          (fun _ => rfl) (by simp only [id_eq]; ring)
      have hdf_d0 : HasDerivAt (fun w => nmmDfDy0 P (y w) w) 0 v1 :=
        (hasDerivAt_const v1 (0 : ℝ)).congr_of_eventuallyEq hdf_ev
      have himpl : nmmD2gDy02 P (y v1) v1 * y' v1 + nmmD2gDv1Dy0 P (y v1) v1 = 0 :=
        hdf_d1.unique hdf_d0
      have harg_pos : 0 < P.r * (P.v0 - v1 - P.C3 * y v1) := mul_pos hr (by linarith)
      have hX_gt1 : 1 < Real.exp (P.r * (P.v0 - v1 - P.C3 * y v1)) :=
        Real.one_lt_exp_iff.mpr harg_pos
      have hX_sub : 0 < Real.exp (P.r * (P.v0 - v1 - P.C3 * y v1)) - 1 := by linarith
      have hgvv_pos : 0 < nmmD2gDv12 P (y v1) v1 := by unfold nmmD2gDv12; positivity
      have hgvy_pos : 0 < nmmD2gDv1Dy0 P (y v1) v1 := mul_pos hC3_pos hgvv_pos
      have hy'_pos : 0 < y' v1 := by
        have h1 : nmmD2gDy02 P (y v1) v1 * y' v1 < 0 := by linarith
        by_contra hle; push Not at hle
        have : 0 ≤ nmmD2gDy02 P (y v1) v1 * y' v1 :=
          mul_nonneg_of_nonpos_of_nonpos (le_of_lt hgyy_neg) hle
        linarith
      rw [(hM_deriv v1 hv1_icc).deriv]
      have hfac_pos : 0 < P.C3 * y' v1 + 1 := by positivity
      positivity
    have hM_mono : StrictMonoOn M (Set.Icc 0 mGI) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 mGI)
      · exact fun v hv => (hM_deriv v hv).continuousAt.continuousWithinAt
      · intro v hv; rw [interior_Icc] at hv; exact hM_pos_deriv v hv
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 mGI := ⟨le_refl 0, le_of_lt hmGI⟩
    have hm_mem : mGI ∈ Set.Icc 0 mGI := ⟨le_of_lt hmGI, le_refl mGI⟩
    have hI1_pos : 0 < M 0 := by
      dsimp only [M]; unfold nmmH
      have hs0 := sigmoid_pos (P.C3 * y 0) (P.v0 - 0) P.r
      have hs1 := sigmoid_lt_one (P.C3 * y 0) (P.v0 - 0) P.r
      have : 0 < 1 - sigmoid (P.C3 * y 0) (P.v0 - 0) P.r := by linarith
      positivity
    have hI1_lt_I2 : M 0 < M mGI := hM_mono h0_mem hm_mem hmGI
    have hI2_lt_chi : M mGI < nmmChi P := by
      dsimp only [M]
      have hsub := (hbranch mGI hm_mem).2.2.2.2.2
      have hX_gt1 : 1 < Real.exp (P.r * (P.v0 - mGI - P.C3 * y mGI)) :=
        Real.one_lt_exp_iff.mpr (mul_pos hr (by linarith))
      have hs_lt_half : sigmoid (P.C3 * y mGI) (P.v0 - mGI) P.r < 1 / 2 := by
        unfold sigmoid
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hH_lt : nmmH P (y mGI) mGI < 1 / 4 := by
        unfold nmmH
        have hsq : 0 < (sigmoid (P.C3 * y mGI) (P.v0 - mGI) P.r - 1 / 2) ^ 2 :=
          sq_pos_of_neg (by linarith)
        nlinarith
      nlinarith
    have hp_deriv : ∀ v1 ∈ Set.Icc 0 mGI,
        HasDerivAt pSNIC ((P.a / P.A) * (M v1 - mu)) v1 := by
      intro v1 hv1
      rcases hbranch v1 hv1 with ⟨hy0, hylt, hyd, hfy, _, _⟩
      exact hasDerivAt_eq
        (hasDerivAt_nmmEqF_pair P hP mu v2 y id (y' v1) 1 v1 hy0 hylt hyd (hasDerivAt_id v1))
        (fun _ => rfl) (by simp only [id_eq]; rw [hfy]; unfold nmmDgDv1; dsimp only [M]; ring)
    refine ⟨hM_mono, hI1_pos, hI1_lt_I2, hI2_lt_chi, ?_, ?_, ?_⟩
    · intro hmu_lt
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 mGI)
      · exact fun v hv => (hp_deriv v hv).continuousAt.continuousWithinAt
      · intro v hv; rw [interior_Icc] at hv
        have hv_icc : v ∈ Set.Icc 0 mGI := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
        rw [(hp_deriv v hv_icc).deriv]
        have hMv : M 0 < M v := hM_mono h0_mem hv_icc hv.1
        exact mul_pos hslope (by linarith)
    · intro hmu_gt
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 mGI)
      · exact fun v hv => (hp_deriv v hv).continuousAt.continuousWithinAt
      · intro v hv; rw [interior_Icc] at hv
        have hv_icc : v ∈ Set.Icc 0 mGI := ⟨le_of_lt hv.1, le_of_lt hv.2⟩
        rw [(hp_deriv v hv_icc).deriv]
        have hMv : M v < M mGI := hM_mono hv_icc hm_mem hv.2
        exact mul_neg_of_pos_of_neg hslope (by linarith)
    · intro hI1_lt hlt_I2
      have hM_cont : ContinuousOn M (Set.Icc 0 mGI) :=
        fun v hv => (hM_deriv v hv).continuousAt.continuousWithinAt
      obtain ⟨v1s, hv1s_icc, hv1s_eq⟩ :=
        intermediate_value_Icc (le_of_lt hmGI) hM_cont ⟨le_of_lt hI1_lt, le_of_lt hlt_I2⟩
      have hv1s_gt0 : 0 < v1s := by
        rcases eq_or_lt_of_le hv1s_icc.1 with h0 | hpos
        · rw [← h0] at hv1s_eq; linarith
        · exact hpos
      have hv1s_ltm : v1s < mGI := by
        rcases eq_or_lt_of_le hv1s_icc.2 with hm | hlt
        · rw [hm] at hv1s_eq; linarith
        · exact hlt
      have hanti_L : StrictAntiOn pSNIC (Set.Icc 0 v1s) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 v1s)
        · exact fun v hv => (hp_deriv v ⟨hv.1, le_trans hv.2 hv1s_icc.2⟩).continuousAt.continuousWithinAt
        · intro v hv; rw [interior_Icc] at hv
          have hv_icc : v ∈ Set.Icc 0 mGI := ⟨le_of_lt hv.1, le_trans (le_of_lt hv.2) hv1s_icc.2⟩
          rw [(hp_deriv v hv_icc).deriv]
          have hMv : M v < M v1s := hM_mono hv_icc hv1s_icc hv.2
          exact mul_neg_of_pos_of_neg hslope (by linarith)
      have hmono_R : StrictMonoOn pSNIC (Set.Icc v1s mGI) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc v1s mGI)
        · exact fun v hv => (hp_deriv v ⟨le_trans hv1s_icc.1 hv.1, hv.2⟩).continuousAt.continuousWithinAt
        · intro v hv; rw [interior_Icc] at hv
          have hv_icc : v ∈ Set.Icc 0 mGI := ⟨le_trans hv1s_icc.1 (le_of_lt hv.1), le_of_lt hv.2⟩
          rw [(hp_deriv v hv_icc).deriv]
          have hMv : M v1s < M v := hM_mono hv1s_icc hv_icc hv.1
          exact mul_pos hslope (by linarith)
      refine ⟨v1s, ⟨⟨hv1s_gt0, hv1s_ltm⟩, ?_, hanti_L, hmono_R, ?_⟩, ?_⟩
      · unfold nmmDgDv1
        change (P.a / P.A) * (M v1s - mu) = 0
        rw [hv1s_eq, sub_self, mul_zero]
      · intro v1 hv1 hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hanti_L ⟨hv1.1, le_of_lt hlt⟩ ⟨le_of_lt hv1s_gt0, le_refl v1s⟩ hlt
        · exact hmono_R ⟨le_refl v1s, le_of_lt hv1s_ltm⟩ ⟨le_of_lt hgt, hv1.2⟩ hgt
      · rintro w ⟨hw_ioo, hdg_w, _, _, _⟩
        have hw_icc : w ∈ Set.Icc 0 mGI := ⟨le_of_lt hw_ioo.1, le_of_lt hw_ioo.2⟩
        have hMw : M w = mu := by
          unfold nmmDgDv1 at hdg_w
          have h1 : M w - mu = 0 := (mul_eq_zero_iff_left (ne_of_gt hslope)).mp hdg_w
          linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hM_mono hw_icc hv1s_icc hlt; linarith
        · have := hM_mono hv1s_icc hw_icc hgt; linarith

end BioProblems.NeuronAstrocyteHyperexcitability
