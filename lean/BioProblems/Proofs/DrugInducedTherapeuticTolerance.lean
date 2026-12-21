import BioProblems.Statements.DrugInducedTherapeuticTolerance

/-!
# Verified Proofs for Drug-Induced Therapeutic Tolerance (Gevertz, Greene & Sontag 2025)

Machine-checked Lean 4 proofs for Gevertz, Greene, Prosperi, Comandante-Lou & Sontag (2025),
*NPJ Systems Biology and Applications*:
1. Parameter bijection, closed-form delay-tracking & sensitive trajectories, and orthant
   invariance (`solution_reparameterization_and_exact_flow`).
2. Exact 5×5 structural identifiability determinant factorization, refutation of the printed
   `(2, 0, 0, 0, 0)` witness, and corrected generic identifiability witness `(2, 0, 1, 0, 0)`
   (`solution_structural_identifiability_determinant`).
3. No-delay structural unidentifiability (`solution_no_delay_unidentifiability`).
-/

namespace BioProblems.Proofs.DrugInducedTherapeuticTolerance

open BioProblems.Statements.DrugInducedTherapeuticTolerance

theorem solution_reparameterization_and_exact_flow :
    TargetReparameterizationAndExactFlow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rS dS α rR dR
    unfold toTransformed fromTransformed
    dsimp only
    ext <;> ring
  · intro a b c d f
    unfold toTransformed fromTransformed
    dsimp only
    ext <;> ring
  · intro dval γ t
    refine ⟨?_, ?_, ?_⟩
    · have hlin : HasDerivAt (fun s : ℝ => -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-γ * s)) (Real.exp (-γ * t) * (-γ)) t :=
        hlin.exp
      have hsub : HasDerivAt (fun s : ℝ => 1 - Real.exp (-γ * s))
          (0 - Real.exp (-γ * t) * (-γ)) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub hexp
      have hmul : HasDerivAt (vTrack dval γ) (dval * (0 - Real.exp (-γ * t) * (-γ))) t :=
        hsub.const_mul dval
      convert hmul using 1
      unfold vTrack
      ring
    · unfold vTrack
      simp
    · intro hdval hγ ht
      unfold vTrack
      have hle : -γ * t ≤ 0 := by nlinarith
      have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr hle
      have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
      constructor
      · nlinarith
      · nlinarith
  · intro S0 a b t
    refine ⟨?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => a * s) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).fun_neg
      have hexp1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t := hneg.exp
      have h2 : HasDerivAt (fun s : ℝ => b * (1 - Real.exp (-s)))
          (b * (0 - Real.exp (-t) * (-1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub hexp1).const_mul b
      have hsum : HasDerivAt (fun s : ℝ => a * s + b * (1 - Real.exp (-s)))
          (a + b * (0 - Real.exp (-t) * (-1))) t := h1.fun_add h2
      have houter : HasDerivAt (sensSol S0 a b)
          (S0 * (Real.exp (a * t + b * (1 - Real.exp (-t))) *
            (a + b * (0 - Real.exp (-t) * (-1))))) t :=
        (hsum.exp).const_mul S0
      convert houter using 1
      unfold sensSol
      ring
    · unfold sensSol
      simp
    · intro hS0
      unfold sensSol
      exact mul_pos hS0 (Real.exp_pos _)
  · intro rS rR dS dR α γ1 γ2 S vdS vdR vα hdS hdR hα hγ1 hγ2 hS hvα
    unfold dS5 dR5 dvdS5 dvdR5 dvα5
    refine ⟨by ring, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

theorem solution_structural_identifiability_determinant :
    TargetStructuralIdentifiabilityDeterminant := by
  have hDet :
      ∀ a b c d f : ℝ,
        (identJac a b c d f).det =
          c ^ 2 * (a + b - d - f) *
            ((a + b - d - f) ^ 2 + 7 * (a - f) - 14 * (b - d) + 12 * c) := by
    intro a b c d f
    -- Three determinant-preserving elementary column operations:
    -- 1. col 1 ← col 1 - col 0   (row 0 becomes [1, 0, 0, 0, 0])
    -- 2. col 4 ← col 4 - col 3   (entry (2, 4) becomes 0, (3, 4) becomes 3c)
    -- 3. col 2 ← col 2 + col 1   (row 1 becomes [2a+2b, -1, 0, 0, 0])
    -- Thus det(identJac) = 1 * (-1) * det(B) for a single compact 3×3 block B!
    let M0 := identJac a b c d f
    let M1 := M0.updateCol 1 (fun i => M0 i 1 - M0 i 0)
    let M2 := M1.updateCol 4 (fun i => M1 i 4 - M1 i 3)
    let M3 := M2.updateCol 2 (fun i => M2 i 2 + M2 i 1)
    have h1 : M0.det = M1.det := by
      have hadd := Matrix.det_updateCol_add_smul_self M0 (i := (1 : Fin 5)) (j := (0 : Fin 5))
        (by decide : (1 : Fin 5) ≠ 0) (-1 : ℝ)
      rw [← hadd]
      congr 1
      ext i j
      by_cases hj : j = 1
      · subst hj; simp [M1, sub_eq_add_neg]
      · simp [M1, Matrix.updateCol_ne hj]
    have h2 : M1.det = M2.det := by
      have hadd := Matrix.det_updateCol_add_smul_self M1 (i := (4 : Fin 5)) (j := (3 : Fin 5))
        (by decide : (4 : Fin 5) ≠ 3) (-1 : ℝ)
      rw [← hadd]
      congr 1
      ext i j
      by_cases hj : j = 4
      · subst hj; simp [M2, sub_eq_add_neg]
      · simp [M2, Matrix.updateCol_ne hj]
    have h3 : M2.det = M3.det := by
      have hadd := Matrix.det_updateCol_add_smul_self M2 (i := (2 : Fin 5)) (j := (1 : Fin 5))
        (by decide : (2 : Fin 5) ≠ 1) (1 : ℝ)
      rw [← hadd]
      congr 1
      ext i j
      by_cases hj : j = 2
      · subst hj; simp [M3]
      · simp [M3, Matrix.updateCol_ne hj]
    change M0.det = _
    rw [h1, h2, h3]
    -- Expand 5×5 along row 0: only M3 0 0 = 1 is nonzero
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    have hr00 : M3 0 0 = 1 := by simp [M3, M2, M1, M0, identJac]
    have hr01 : M3 0 1 = 0 := by simp [M3, M2, M1, M0, identJac]
    have hr02 : M3 0 2 = 0 := by simp [M3, M2, M1, M0, identJac]
    have hr03 : M3 0 3 = 0 := by simp [M3, M2, M1, M0, identJac]
    have hr04 : M3 0 4 = 0 := by simp [M3, M2, M1, M0, identJac]
    rw [hr00, hr01, hr02, hr03, hr04]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    -- Expand 4×4 minor along row 0 (row 1 of M3): only entry (0, 0) = -1 is nonzero!
    set N4 : Matrix (Fin 4) (Fin 4) ℝ := M3.submatrix Fin.succ (Fin.succAbove 0)
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hr10 : N4 0 0 = -1 := by simp [N4, M3, M2, M1, M0, identJac]
    have hr11 : N4 0 1 = 0 := by simp [N4, M3, M2, M1, M0, identJac]
    have hr12 : N4 0 2 = 0 := by simp [N4, M3, M2, M1, M0, identJac]
    have hr13 : N4 0 3 = 0 := by simp [N4, M3, M2, M1, M0, identJac]
    rw [hr10, hr11, hr12, hr13]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    -- Identify the single resulting 3×3 lower-right block B explicitly
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
      ![-a - b + d + f, c, 0],
      ![-3 * a ^ 2 - 6 * a * b + 2 * a * d + 2 * a * f + a - 3 * b ^ 2 + 2 * b * d + 2 * b * f +
          4 * b - 3 * c + d ^ 2 + 2 * d * f - 4 * d + f ^ 2 - f,
        2 * a * c + 2 * b * c + 2 * c * d + 2 * c * f - 4 * c,
        3 * c],
      ![-6 * a ^ 3 - 18 * a ^ 2 * b + 3 * a ^ 2 * d + 3 * a ^ 2 * f + 4 * a ^ 2 - 18 * a * b ^ 2 +
          6 * a * b * d + 6 * a * b * f + 26 * a * b - 12 * a * c + 2 * a * d ^ 2 +
          4 * a * d * f - 11 * a * d + 2 * a * f ^ 2 - 3 * a * f - a - 6 * b ^ 3 +
          3 * b ^ 2 * d + 3 * b ^ 2 * f + 22 * b ^ 2 - 12 * b * c + 2 * b * d ^ 2 +
          4 * b * d * f - 14 * b * d + 2 * b * f ^ 2 - 6 * b * f - 11 * b - 3 * c * d -
          3 * c * f + 10 * c + d ^ 3 + 3 * d ^ 2 * f - 8 * d ^ 2 + 3 * d * f ^ 2 -
          9 * d * f + 11 * d + f ^ 3 - f ^ 2 + f,
        3 * a ^ 2 * c + 6 * a * b * c + 4 * a * c * d + 4 * a * c * f - 11 * a * c +
          3 * b ^ 2 * c + 4 * b * c * d + 4 * b * c * f - 14 * b * c + 3 * c * d ^ 2 +
          6 * c * d * f - 16 * c * d + 3 * c * f ^ 2 - 9 * c * f + 11 * c,
        8 * a * c + 8 * b * c + 7 * c * d + 7 * c * f - 10 * c]
    ]
    have hB : N4.submatrix Fin.succ (Fin.succAbove 0) = B := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [B, N4, M3, M2, M1, M0, identJac] <;> ring
    rw [hB, Matrix.det_fin_three]
    simp [B]
    ring
  refine ⟨hDet, ?_, ?_, ?_⟩
  · intro rS dS α rR dR
    rw [hDet]
    ring
  · intro a b d f
    rw [hDet]
    ring
  · constructor
    · rw [hDet]; norm_num
    · rw [hDet]; norm_num

theorem solution_no_delay_unidentifiability :
    TargetNoDelayUnidentifiability := by
  refine ⟨?_, ?_⟩
  · intro a b t
    constructor
    · have hlin : HasDerivAt (fun s : ℝ => (a + b) * s) (a + b) t := by
        simpa using (hasDerivAt_id t).const_mul (a + b)
      have hexp : HasDerivAt (sensNoDelay a b) (Real.exp ((a + b) * t) * (a + b)) t := hlin.exp
      convert hexp using 1
      unfold sensNoDelay
      ring
    · unfold sensNoDelay
      simp
  · intro a b a' b' t hab
    unfold sensNoDelay
    rw [hab]

/- Table 1, Eqs. (10)–(25), Optimal control problem, Fig. 8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11982405.1/PMC11982405.1.xml -/


theorem solution_budget_relaxation (a m b t u v : ℝ)
    (ham : a < m) (hmb : m < b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a*t ≤ budgetCost a m b t u v ∧
    (budgetCost a m b t u v = a*t ↔ u=0 ∧ v=0) := by
  unfold budgetCost
  have hx := mul_nonneg (sub_nonneg.mpr ham.le) hu
  have hy := mul_nonneg (sub_nonneg.mpr (ham.trans hmb).le) hv
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have x : (m-a)*u = 0 := by linarith
    have y : (b-a)*v = 0 := by linarith
    exact ⟨(mul_eq_zero.mp x).resolve_left (sub_ne_zero.mpr ham.ne'),
      (mul_eq_zero.mp y).resolve_left (sub_ne_zero.mpr (ham.trans hmb).ne')⟩
  · rintro ⟨rfl,rfl⟩
    ring

theorem solution_flow_composition (s r a b c d e f : ℝ) :
    propagate (propagate s r a b c).1 (propagate s r a b c).2 d e f =
      propagate s r (d*a) (e*b) (f*a+e*c) := by
  simp only [propagate, Prod.mk.injEq]
  constructor <;> ring

theorem solution_global_sandwich (cost : ℝ) (lower : ℕ → ℝ)
    (err : ℕ → ℝ) (he : Filter.Tendsto err Filter.atTop (nhds 0))
    (other : ℝ) (hb : ∀ n, cost ≤ lower n)
    (ha : ∀ n, lower n ≤ other + err n) : cost ≤ other := by
  have hlim := he.const_add other
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => (hb n).trans (ha n))

theorem solution_segment_dose (a b : ℝ) :
    2 * Real.exp ((a+b)/2) ≤ Real.exp a + Real.exp b := by
  have h := sq_nonneg (Real.exp (a/2) - Real.exp (b/2))
  rw [sub_sq, sq, sq, ← Real.exp_add, ← Real.exp_add, mul_assoc,
      ← Real.exp_add, show a/2+a/2 = a by ring, show b/2+b/2 = b by ring,
      show a/2+b/2 = (a+b)/2 by ring] at h
  linarith

end BioProblems.Proofs.DrugInducedTherapeuticTolerance
