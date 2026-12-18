import BioProblems.Statements.ProteinFoldingStabilizerOpt

/-!
# Formal Proofs for Optimal Strategy for Stabilizing Protein Folding Intermediates

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified mathematical errata for:

Mengshou Wang, Liangrong Peng, Baoguo Jia & Liu Hong (2024),
*Optimal Strategy for Stabilizing Protein Folding Intermediates*,
arXiv:2408.05224 (q-bio.BM, math.OC), `Manuscript.tex`.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ProteinFoldingStabilizerOpt

noncomputable section

open Matrix Finset Filter Topology

/-! ### Auxiliary Analytical & Calculus Helpers -/

private lemma hasDerivAt_linear (a b x : ℝ) :
    HasDerivAt (fun t => a * t + b) a x := by
  simpa [mul_one] using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  have h1 : HasDerivAt (fun s => c * s) c t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul c
  exact h1.exp.congr_deriv (by ring)

private lemma hasDerivAt_sqrt_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have hfn : (fun t => Real.sqrt (f t)) = (fun t => (f t) ^ ((1 : ℝ) / 2)) := by
    ext t; exact Real.sqrt_eq_rpow (f t)
  rw [hfn]
  have hr := hf.rpow_const (p := (1 : ℝ) / 2) (Or.inl (ne_of_gt hpos))
  refine hr.congr_deriv ?_
  have h1 : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
  rw [h1, Real.rpow_neg (le_of_lt hpos), ← Real.sqrt_eq_rpow (f x)]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]

/-- Fast pure-ring identity for 4D Routh-Hurwitz `Delta_3` in aggregated invariants. -/
private lemma routh_hurwitz_4d_delta3_ident (v r Q2 Q3 e m s : ℝ) :
    (v + s + m) * (Q2 + s * r + m * v) * (Q3 + s * e + m * Q2) -
      (Q3 + s * e + m * Q2) ^ 2 - (v + s + m) ^ 2 * (m * Q3) =
    m ^ 3 * (Q2 * v - Q3) +
      m ^ 2 * s * ((Q2 * r - Q3) + (Q2 * v - Q3) + e * v) +
      m ^ 2 * v * (Q2 * v - Q3) +
      m * s ^ 2 * ((Q2 * r - Q3) + e * r + e * v) +
      m * s * (Q2 * (Q2 - e) + v * (Q2 * r - Q3) + Q3 * r + e * v ^ 2) +
      m * Q2 * (Q2 * v - Q3) +
      s ^ 3 * (e * r) +
      s ^ 2 * (e * (Q2 - e) + Q3 * r + e * r * v) +
      s * (Q2 * Q3 + e * (Q2 * v - 2 * Q3) + Q3 * r * v) +
      Q3 * (Q2 * v - Q3) := by
  ring

/-- Exact positive root identity for `x = (sqrt(eta^2 + 4 * kappa * P) - eta) / 2`. -/
private lemma pos_quad_root_ident {κ P η : ℝ} (hκ : 0 < κ) (hP : 0 < P) :
    0 < (Real.sqrt (η ^ 2 + 4 * κ * P) - η) / 2 ∧
    ((Real.sqrt (η ^ 2 + 4 * κ * P) - η) / 2) ^ 2 +
      η * ((Real.sqrt (η ^ 2 + 4 * κ * P) - η) / 2) - κ * P = 0 := by
  have hdisc : 0 < η ^ 2 + 4 * κ * P := by nlinarith
  have hsq : Real.sqrt (η ^ 2 + 4 * κ * P) ^ 2 = η ^ 2 + 4 * κ * P :=
    Real.sq_sqrt (le_of_lt hdisc)
  have hrt_gt : η < Real.sqrt (η ^ 2 + 4 * κ * P) := by
    by_cases hη : η ≤ 0
    · linarith [Real.sqrt_pos.mpr hdisc]
    · push Not at hη
      have h1 : η ^ 2 < Real.sqrt (η ^ 2 + 4 * κ * P) ^ 2 := by nlinarith
      nlinarith [Real.sqrt_nonneg (η ^ 2 + 4 * κ * P)]
  exact ⟨by linarith, by nlinarith⟩

/-- Bounds on `x = (sqrt((S - P + κ)^2 + 4 κ P) - (S - P + κ)) / 2` for `κ, P > 0`, `S ≥ 0`. -/
private lemma pos_quad_root_bounds {κ P S : ℝ} (hκ : 0 < κ) (hP : 0 < P) (hS : 0 ≤ S) :
    0 < (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - (S - P + κ)) / 2 ∧
    (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - (S - P + κ)) / 2 ≤ P ∧
    0 ≤ (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - (S - P + κ)) / 2 + S - P ∧
    (S = 0 → (Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) - (S - P + κ)) / 2 = P) := by
  set η := S - P + κ
  set x := (Real.sqrt (η ^ 2 + 4 * κ * P) - η) / 2
  have hroot := pos_quad_root_ident (η := η) hκ hP
  have hx_pos : 0 < x := hroot.1
  have hquad : x ^ 2 + η * x - κ * P = 0 := hroot.2
  have hfact : (P - x) * κ = x * (x + S - P) := by dsimp [η] at hquad; linarith
  have hx_le_P : x ≤ P := by
    by_contra hgt
    push Not at hgt
    have h1 : (P - x) * κ < 0 := by nlinarith
    have h2 : 0 < x * (x + S - P) := by nlinarith
    linarith
  have hS_free_nn : 0 ≤ x + S - P := by
    have h1 : 0 ≤ (P - x) * κ := by nlinarith
    nlinarith
  refine ⟨hx_pos, hx_le_P, hS_free_nn, ?_⟩
  intro hS0
  have hdisc0 : η ^ 2 + 4 * κ * P = (κ + P) ^ 2 := by dsimp [η]; rw [hS0]; ring
  dsimp [x]
  rw [hdisc0, Real.sqrt_sq (by linarith)]
  dsimp [η]; rw [hS0]; ring

/-- If `HasDerivAt w d τ₀` with `d > 0`, `0 < τ₀`, `w τ₀ = 0`, and `w τ > 0` on `[0, τ₀)`,
    contradiction. -/
private lemma not_hasDerivAt_pos_of_first_zero {w : ℝ → ℝ} {τ₀ d : ℝ}
    (hτ₀ : 0 < τ₀) (hd : 0 < d) (hw : HasDerivAt w d τ₀)
    (hzero : w τ₀ = 0) (hpos : ∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w τ) : False := by
  have hslope : Tendsto (fun τ => (τ - τ₀)⁻¹ * (w τ - w τ₀)) (𝓝[≠] τ₀) (𝓝 d) := by
    have h0 := hasDerivAt_iff_tendsto_slope.mp hw
    have hfun : slope w τ₀ = fun τ => (τ - τ₀)⁻¹ * (w τ - w τ₀) := by
      ext τ; simp [slope, vsub_eq_sub, smul_eq_mul]
    rwa [hfun] at h0
  have hslope_left : Tendsto (fun τ => (τ - τ₀)⁻¹ * (w τ - w τ₀)) (𝓝[<] τ₀) (𝓝 d) :=
    hslope.mono_left (nhdsWithin_mono τ₀ fun _ hx => ne_of_lt hx)
  have hev1 : ∀ᶠ τ in 𝓝[<] τ₀, 0 < (τ - τ₀)⁻¹ * (w τ - w τ₀) :=
    hslope_left.eventually (Ioi_mem_nhds hd)
  have hev2 : ∀ᶠ τ in 𝓝[<] τ₀, 0 < τ :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hτ₀)
  have hev3 : ∀ᶠ τ in 𝓝[<] τ₀, τ < τ₀ := self_mem_nhdsWithin
  rcases (hev2.and (hev3.and hev1)).exists with ⟨τ, hτ_pos, hτ_lt, hq_pos⟩
  have hwτ : 0 < w τ := hpos τ (le_of_lt hτ_pos) hτ_lt
  have hdenom_neg : (τ - τ₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr hτ_lt)
  rw [hzero, sub_zero] at hq_pos
  have hneg : (τ - τ₀)⁻¹ * w τ < 0 := mul_neg_of_neg_of_pos hdenom_neg hwτ
  linarith

/-- First-zero extraction for a pair of continuous functions strictly positive at `0` on `[0, T]`. -/
private lemma exists_first_zero_pair {w₁ w₂ : ℝ → ℝ} {T : ℝ}
    (hc1 : ContinuousOn w₁ (Set.Icc 0 T)) (hc2 : ContinuousOn w₂ (Set.Icc 0 T))
    (h01 : 0 < w₁ 0) (h02 : 0 < w₂ 0)
    (hneg : ∃ τ ∈ Set.Icc 0 T, w₁ τ ≤ 0 ∨ w₂ τ ≤ 0) :
    ∃ τ₀ ∈ Set.Ioc 0 T,
      (∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w₁ τ ∧ 0 < w₂ τ) ∧
      0 ≤ w₁ τ₀ ∧ 0 ≤ w₂ τ₀ ∧ (w₁ τ₀ = 0 ∨ w₂ τ₀ = 0) := by
  let Z : Set ℝ := {τ ∈ Set.Icc 0 T | w₁ τ ≤ 0 ∨ w₂ τ ≤ 0}
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed (Set.Icc 0 T ∩ w₁ ⁻¹' Set.Iic 0) :=
      hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h2 : IsClosed (Set.Icc 0 T ∩ w₂ ⁻¹' Set.Iic 0) :=
      hc2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    convert h1.union h2 using 1
    ext τ
    simp only [Z, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_ofPred_eq]
    tauto
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset hZ_closed (fun _ hx => hx.1)
  rcases hZ_comp.exists_isMinOn hneg continuousOn_id with ⟨τ₀, hτ₀_mem, hτ₀_min⟩
  have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := hτ₀_mem.1
  have hτ₀_pos : 0 < τ₀ := by
    rcases eq_or_lt_of_le hτ₀_Icc.1 with h0 | hpos
    · exfalso
      rcases hτ₀_mem.2 with h1 | h2 <;> rw [← h0] at * <;> linarith
    · exact hpos
  have hpos_before : ∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w₁ τ ∧ 0 < w₂ τ := by
    intro τ h0 hlt
    have hnot : τ ∉ Z := fun hmem => not_le_of_gt hlt (hτ₀_min hmem)
    have hIcc : τ ∈ Set.Icc 0 T := ⟨h0, le_trans (le_of_lt hlt) hτ₀_Icc.2⟩
    simp only [Z, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hIcc
  have hlim_nn : ∀ (w : ℝ → ℝ), ContinuousOn w (Set.Icc 0 T) →
      (∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w τ) → 0 ≤ w τ₀ := by
    intro w hcw hwp
    have hlim : Tendsto w (𝓝[<] τ₀) (𝓝 (w τ₀)) := by
      have hsub : Set.Ioo 0 τ₀ ⊆ Set.Icc 0 T := fun x hx =>
        ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hτ₀_Icc.2⟩
      rw [(nhdsWithin_Ioo_eq_nhdsLT hτ₀_pos).symm]
      exact (hcw τ₀ hτ₀_Icc).mono_left (nhdsWithin_mono τ₀ hsub)
    have hev : ∀ᶠ τ in 𝓝[<] τ₀, 0 ≤ w τ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hτ₀_pos),
        self_mem_nhdsWithin] with τ h0 hlt
      exact le_of_lt (hwp τ (le_of_lt h0) hlt)
    exact ge_of_tendsto hlim hev
  have hnn1 := hlim_nn w₁ hc1 (fun τ h0 hlt => (hpos_before τ h0 hlt).1)
  have hnn2 := hlim_nn w₂ hc2 (fun τ h0 hlt => (hpos_before τ h0 hlt).2)
  have heq0 : w₁ τ₀ = 0 ∨ w₂ τ₀ = 0 := by
    rcases hτ₀_mem.2 with h1 | h2
    · exact Or.inl (le_antisymm h1 hnn1)
    · exact Or.inr (le_antisymm h2 hnn2)
  exact ⟨τ₀, ⟨hτ₀_pos, hτ₀_Icc.2⟩, hpos_before, hnn1, hnn2, heq0⟩

/-- First-zero extraction for a triple of continuous functions strictly positive at `0`. -/
private lemma exists_first_zero_triple {w₁ w₂ w₃ : ℝ → ℝ} {T : ℝ}
    (hc1 : ContinuousOn w₁ (Set.Icc 0 T)) (hc2 : ContinuousOn w₂ (Set.Icc 0 T))
    (hc3 : ContinuousOn w₃ (Set.Icc 0 T))
    (h01 : 0 < w₁ 0) (h02 : 0 < w₂ 0) (h03 : 0 < w₃ 0)
    (hneg : ∃ τ ∈ Set.Icc 0 T, w₁ τ ≤ 0 ∨ w₂ τ ≤ 0 ∨ w₃ τ ≤ 0) :
    ∃ τ₀ ∈ Set.Ioc 0 T,
      (∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w₁ τ ∧ 0 < w₂ τ ∧ 0 < w₃ τ) ∧
      0 ≤ w₁ τ₀ ∧ 0 ≤ w₂ τ₀ ∧ 0 ≤ w₃ τ₀ ∧ (w₁ τ₀ = 0 ∨ w₂ τ₀ = 0 ∨ w₃ τ₀ = 0) := by
  let Z : Set ℝ := {τ ∈ Set.Icc 0 T | w₁ τ ≤ 0 ∨ w₂ τ ≤ 0 ∨ w₃ τ ≤ 0}
  have hZ_closed : IsClosed Z := by
    have h1 : IsClosed (Set.Icc 0 T ∩ w₁ ⁻¹' Set.Iic 0) :=
      hc1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h2 : IsClosed (Set.Icc 0 T ∩ w₂ ⁻¹' Set.Iic 0) :=
      hc2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have h3 : IsClosed (Set.Icc 0 T ∩ w₃ ⁻¹' Set.Iic 0) :=
      hc3.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    convert (h1.union h2).union h3 using 1
    ext τ
    simp only [Z, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
      Set.mem_ofPred_eq]
    tauto
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset hZ_closed (fun _ hx => hx.1)
  rcases hZ_comp.exists_isMinOn hneg continuousOn_id with ⟨τ₀, hτ₀_mem, hτ₀_min⟩
  have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := hτ₀_mem.1
  have hτ₀_pos : 0 < τ₀ := by
    rcases eq_or_lt_of_le hτ₀_Icc.1 with h0 | hpos
    · exfalso
      rcases hτ₀_mem.2 with h1 | h2 | h3 <;> rw [← h0] at * <;> linarith
    · exact hpos
  have hpos_before : ∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w₁ τ ∧ 0 < w₂ τ ∧ 0 < w₃ τ := by
    intro τ h0 hlt
    have hnot : τ ∉ Z := fun hmem => not_le_of_gt hlt (hτ₀_min hmem)
    have hIcc : τ ∈ Set.Icc 0 T := ⟨h0, le_trans (le_of_lt hlt) hτ₀_Icc.2⟩
    simp only [Z, Set.mem_ofPred_eq, not_and, not_or, not_le] at hnot
    exact hnot hIcc
  have hlim_nn : ∀ (w : ℝ → ℝ), ContinuousOn w (Set.Icc 0 T) →
      (∀ τ, 0 ≤ τ → τ < τ₀ → 0 < w τ) → 0 ≤ w τ₀ := by
    intro w hcw hwp
    have hlim : Tendsto w (𝓝[<] τ₀) (𝓝 (w τ₀)) := by
      have hsub : Set.Ioo 0 τ₀ ⊆ Set.Icc 0 T := fun x hx =>
        ⟨le_of_lt hx.1, le_trans (le_of_lt hx.2) hτ₀_Icc.2⟩
      rw [(nhdsWithin_Ioo_eq_nhdsLT hτ₀_pos).symm]
      exact (hcw τ₀ hτ₀_Icc).mono_left (nhdsWithin_mono τ₀ hsub)
    have hev : ∀ᶠ τ in 𝓝[<] τ₀, 0 ≤ w τ := by
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hτ₀_pos),
        self_mem_nhdsWithin] with τ h0 hlt
      exact le_of_lt (hwp τ (le_of_lt h0) hlt)
    exact ge_of_tendsto hlim hev
  have hnn1 := hlim_nn w₁ hc1 (fun τ h0 hlt => (hpos_before τ h0 hlt).1)
  have hnn2 := hlim_nn w₂ hc2 (fun τ h0 hlt => (hpos_before τ h0 hlt).2.1)
  have hnn3 := hlim_nn w₃ hc3 (fun τ h0 hlt => (hpos_before τ h0 hlt).2.2)
  have heq0 : w₁ τ₀ = 0 ∨ w₂ τ₀ = 0 ∨ w₃ τ₀ = 0 := by
    rcases hτ₀_mem.2 with h1 | h2 | h3
    · exact Or.inl (le_antisymm h1 hnn1)
    · exact Or.inr (Or.inl (le_antisymm h2 hnn2))
    · exact Or.inr (Or.inr (le_antisymm h3 hnn3))
  exact ⟨τ₀, ⟨hτ₀_pos, hτ₀_Icc.2⟩, hpos_before, hnn1, hnn2, hnn3, heq0⟩

/-- Fast scalar eigenvector algebraic identities for Appendix A1 in-vivo two-state solution. -/
private lemma vivo2_eigen_coeffs {a b g l1 l2 D1 D2 : ℝ}
    (hdiff : l1 - l2 ≠ 0) (hsum : l1 + l2 = -(a + b + g)) (hprod : l1 * l2 = b * g) :
    let C11 := (b * D2 - (a + g + l2) * D1) / (l1 - l2)
    let C12 := (-b * D2 + (a + g + l1) * D1) / (l1 - l2)
    let C21 := (a * D1 + (a + g + l1) * D2) / (l1 - l2)
    let C22 := (-a * D1 - (a + g + l2) * D2) / (l1 - l2)
    C11 * l1 = -(a + g) * C11 + b * C21 ∧
    C12 * l2 = -(a + g) * C12 + b * C22 ∧
    C21 * l1 = a * C11 - b * C21 ∧
    C22 * l2 = a * C12 - b * C22 := by
  dsimp only
  have h1 : l1 ^ 2 = -(a + b + g) * l1 - b * g := by
    linear_combination l1 * hsum - hprod
  have h2 : l2 ^ 2 = -(a + b + g) * l2 - b * g := by
    linear_combination l2 * hsum - hprod
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hdiff]; linear_combination -D1 * hprod - D1 * (a + g) * hsum
  · field_simp [hdiff]; linear_combination D1 * hprod + D1 * (a + g) * hsum
  · field_simp [hdiff]; linear_combination D2 * h1 + D1 * a * hsum
  · field_simp [hdiff]; linear_combination -D2 * h2 - D1 * a * hsum

/-- Helper for Suite 1(c): in-vitro three-state equilibrium verification. -/
private lemma vitro3_equilibrium_proof (p : ThreeStateParams) (hp : p.PosInVitro) :
    rhsThreeState p false (Uss_vitro3 p) (Iss_vitro3 p) (Fss_vitro3 p)
      (ISss_vitro3 p) (Sss_vitro3 p) 0 = (0, 0, 0, 0, 0) ∧
    Uss_vitro3 p + Iss_vitro3 p + Fss_vitro3 p + ISss_vitro3 p = p.P_tot ∧
    ISss_vitro3 p + Sss_vitro3 p = p.S_tot ∧
    0 < Uss_vitro3 p ∧ 0 < Iss_vitro3 p ∧ 0 < Fss_vitro3 p ∧
    0 ≤ ISss_vitro3 p ∧ 0 ≤ Sss_vitro3 p ∧
    ISIss_vitro3 p =
      p.P_tot - (Real.sqrt (p.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot) - p.eta2) /
        (2 * (1 + p.K_uf_tilde)) := by
  rcases hp with ⟨h1, h2, h3, h4, h5, h6, hP, hS⟩
  have hKui : 0 < p.K_ui := div_pos h1 h2
  have hKif : 0 < p.K_if := div_pos h3 h4
  have hKis : 0 < p.K_is := div_pos h5 h6
  have hD : 0 < 1 + p.K_ui + p.K_ui * p.K_if := by positivity
  have hkap : 0 < p.kappa2 := by unfold ThreeStateParams.kappa2; positivity
  set x := (Real.sqrt ((p.S_tot - p.P_tot + p.kappa2) ^ 2 + 4 * p.kappa2 * p.P_tot) -
    (p.S_tot - p.P_tot + p.kappa2)) / 2
  have hb := pos_quad_root_bounds hkap hP hS
  have hx_pos : 0 < x := hb.1
  have hx_le : x ≤ p.P_tot := hb.2.1
  have hx_sf : 0 ≤ x + p.S_tot - p.P_tot := hb.2.2.1
  have hU_eq : Uss_vitro3 p = x / (1 + p.K_ui + p.K_ui * p.K_if) := by
    unfold Uss_vitro3 ThreeStateParams.eta2; dsimp [x]; rw [div_div]
  have hI_eq : Iss_vitro3 p = p.K_ui * x / (1 + p.K_ui + p.K_ui * p.K_if) := by
    unfold Iss_vitro3; rw [hU_eq]; ring
  have hF_eq : Fss_vitro3 p = p.K_ui * p.K_if * x / (1 + p.K_ui + p.K_ui * p.K_if) := by
    unfold Fss_vitro3; rw [hU_eq]; ring
  have hUIF : Uss_vitro3 p + Iss_vitro3 p + Fss_vitro3 p = x := by
    rw [hU_eq, hI_eq, hF_eq]; field_simp [ne_of_gt hD]
  have hIS_eq : ISss_vitro3 p = p.P_tot - x := by unfold ISss_vitro3; linarith
  have hS_eq : Sss_vitro3 p = p.S_tot - p.P_tot + x := by unfold Sss_vitro3; linarith
  have hquad : x ^ 2 + (p.S_tot - p.P_tot + p.kappa2) * x - p.kappa2 * p.P_tot = 0 :=
    (pos_quad_root_ident (η := p.S_tot - p.P_tot + p.kappa2) hkap hP).2
  have hstep1 : -p.k_ui_p * Uss_vitro3 p + p.k_ui_m * Iss_vitro3 p = 0 := by
    rw [hU_eq, hI_eq]; unfold ThreeStateParams.K_ui
    field_simp [ne_of_gt h2, ne_of_gt hD]; ring
  have hstep2 : p.k_if_p * Iss_vitro3 p - p.k_if_m * Fss_vitro3 p = 0 := by
    rw [hI_eq, hF_eq]; unfold ThreeStateParams.K_if
    field_simp [ne_of_gt h4, ne_of_gt hD]; ring
  have hbind : p.k_is_p * Iss_vitro3 p * Sss_vitro3 p - p.k_is_m * ISss_vitro3 p = 0 := by
    rw [hI_eq, hS_eq, hIS_eq]
    have hquad' : (p.P_tot - x) * p.kappa2 = x * (p.S_tot - p.P_tot + x) := by linarith
    have hKprod : p.k_is_p * (p.K_ui * x / (1 + p.K_ui + p.K_ui * p.K_if)) =
        p.k_is_m * x / p.kappa2 := by
      unfold ThreeStateParams.kappa2 ThreeStateParams.K_is
      field_simp [ne_of_gt h5, ne_of_gt h6, ne_of_gt hKui, ne_of_gt hD]
    rw [hKprod]
    field_simp [ne_of_gt hkap]
    nlinarith
  have hrhs : rhsThreeState p false (Uss_vitro3 p) (Iss_vitro3 p) (Fss_vitro3 p)
      (ISss_vitro3 p) (Sss_vitro3 p) 0 = (0, 0, 0, 0, 0) := by
    simp only [rhsThreeState, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact Prod.ext (by linarith) (Prod.ext (by linarith)
      (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))))
  have hISI_eq : ISIss_vitro3 p =
      p.P_tot - (Real.sqrt (p.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot) - p.eta2) /
        (2 * (1 + p.K_uf_tilde)) := by
    have h1' : ISIss_vitro3 p = p.P_tot - (1 + p.K_ui * p.K_if) * Uss_vitro3 p := by
      unfold ISIss_vitro3 ISss_vitro3 Fss_vitro3; ring
    have hpos1 : 0 < 1 + p.K_ui * p.K_if := by positivity
    have hfrac : (1 + p.K_ui * p.K_if) * (x / (1 + p.K_ui + p.K_ui * p.K_if)) =
        x / (1 + p.K_uf_tilde) := by
      unfold ThreeStateParams.K_uf_tilde
      have hpos2' : 0 < 1 + p.K_ui / (1 + p.K_ui * p.K_if) := by positivity
      field_simp [ne_of_gt hD, ne_of_gt hpos1, ne_of_gt hpos2']
      ring
    have hdiv2 : x / (1 + p.K_uf_tilde) =
        (Real.sqrt (p.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot) - p.eta2) /
          (2 * (1 + p.K_uf_tilde)) := by
      unfold ThreeStateParams.eta2; dsimp [x]; rw [div_div]
    rw [h1', hU_eq, hfrac, hdiv2]
  refine ⟨hrhs, by linarith, by linarith,
    by rw [hU_eq]; exact div_pos hx_pos hD,
    by unfold Iss_vitro3; rw [hU_eq]; exact mul_pos hKui (div_pos hx_pos hD),
    by unfold Fss_vitro3; rw [hU_eq]; exact mul_pos (mul_pos hKui hKif) (div_pos hx_pos hD),
    by rw [hIS_eq]; linarith,
    by rw [hS_eq]; linarith,
    hISI_eq⟩

/-! ### Suite 1: Conservation Laws, Exact Steady States & Verbatim Erratum 2 (Eqs. 1–5, Table 1, App. A1–A2) -/

/-- **Suite 1 (`solution_conservation_equilibria_and_erratum2`)**:
    1. Exact protein and stabilizer conservation identities for all 4 mass-action kinetic models
       (Eqs. 4–5).
    2. Exact equilibrium verification, positivity, saturation bounds, and three-state-to-two-state
       reduction (`K_uf_tilde`, repaired `kappa_2`) across all 4 models in Table 1.
    3. **Verbatim Erratum 2a (Appendix A1 L649)**: printed in-vivo two-state `[F](t)` with
       `- K_g * K_uf` violates both ODEs by `±2 k_uf^+ K_g`, violates the initial condition by
       `-2 K_g K_uf`, and limits to unphysical `-K_g K_uf < 0`, whereas `+ K_g * K_uf` solves
       the ODE and IC identically.
    4. **Verbatim Erratum 2b (Appendix A1 L688–712)**: all Hurwitz invariants of the in-vivo
       three-state matrix `A` (L698–703) are strictly positive (`Re(lambda_i) < 0`), so any
       eigenvector mode `v * exp(-lambda * t)` with `lambda < 0` solves `X' = -A X != A X` and
       diverges exponentially as `t -> +infty`, whereas `v * exp(lambda * t)` solves `X' = A X`
       and decays to `0`. -/
theorem solution_conservation_equilibria_and_erratum2 :
    -- (1a) Exact conservation laws (in-vitro & in-vivo, two-state & three-state)
    (∀ (p : TwoStateParams) (U F FS S u : ℝ),
      let rVitro := rhsTwoState p false U F FS S u
      let rVivo := rhsTwoState p true U F FS S u
      rVitro.1 + rVitro.2.1 + rVitro.2.2.1 = 0 ∧
      rVitro.2.2.1 + rVitro.2.2.2 = u ∧
      rVivo.1 + rVivo.2.1 + rVivo.2.2.1 = p.k_g_p - p.k_g_m * U ∧
      rVivo.2.2.1 + rVivo.2.2.2 = u) ∧
    (∀ (p : ThreeStateParams) (U I F IS S u : ℝ),
      let rVitro := rhsThreeState p false U I F IS S u
      let rVivo := rhsThreeState p true U I F IS S u
      rVitro.1 + rVitro.2.1 + rVitro.2.2.1 + rVitro.2.2.2.1 = 0 ∧
      rVitro.2.2.2.1 + rVitro.2.2.2.2 = u ∧
      rVivo.1 + rVivo.2.1 + rVivo.2.2.1 + rVivo.2.2.2.1 = p.k_g_p - p.k_g_m * U ∧
      rVivo.2.2.2.1 + rVivo.2.2.2.2 = u) ∧
    -- (1b) In-vitro two-state exact equilibrium, positivity & S_tot = 0 degeneration (Table 1)
    (∀ (p : TwoStateParams), p.PosInVitro →
      rhsTwoState p false (Uss_vitro2 p) (Fss_vitro2 p) (FSss_vitro2 p) (Sss_vitro2 p) 0 =
        (0, 0, 0, 0) ∧
      Uss_vitro2 p + Fss_vitro2 p + FSss_vitro2 p = p.P_tot ∧
      FSss_vitro2 p + Sss_vitro2 p = p.S_tot ∧
      0 < Uss_vitro2 p ∧ 0 < Fss_vitro2 p ∧ 0 ≤ FSss_vitro2 p ∧ 0 ≤ Sss_vitro2 p ∧
      Uss_vitro2 p ≤ U0_vitro2 p ∧ F0_vitro2 p ≤ FSFss_vitro2 p ∧ FSFss_vitro2 p < p.P_tot ∧
      (p.S_tot = 0 → Uss_vitro2 p = U0_vitro2 p ∧ FSFss_vitro2 p = F0_vitro2 p)) ∧
    -- (1c) In-vitro three-state exact equilibrium & effective two-state identity (Table 1)
    (∀ (p : ThreeStateParams), p.PosInVitro →
      rhsThreeState p false (Uss_vitro3 p) (Iss_vitro3 p) (Fss_vitro3 p)
        (ISss_vitro3 p) (Sss_vitro3 p) 0 = (0, 0, 0, 0, 0) ∧
      Uss_vitro3 p + Iss_vitro3 p + Fss_vitro3 p + ISss_vitro3 p = p.P_tot ∧
      ISss_vitro3 p + Sss_vitro3 p = p.S_tot ∧
      0 < Uss_vitro3 p ∧ 0 < Iss_vitro3 p ∧ 0 < Fss_vitro3 p ∧
      0 ≤ ISss_vitro3 p ∧ 0 ≤ Sss_vitro3 p ∧
      ISIss_vitro3 p =
        p.P_tot - (Real.sqrt (p.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot) - p.eta2) /
          (2 * (1 + p.K_uf_tilde))) ∧
    -- (1d) In-vivo two-state & three-state exact equilibria (Table 1)
    (∀ (p : TwoStateParams), p.PosInVivo →
      rhsTwoState p true (Uss_vivo2 p) (Fss_vivo2 p) (FSss_vivo2 p) (Sss_vivo2 p) 0 =
        (0, 0, 0, 0) ∧
      FSss_vivo2 p + Sss_vivo2 p = p.S_tot ∧
      0 < Uss_vivo2 p ∧ 0 < Fss_vivo2 p ∧ 0 ≤ FSss_vivo2 p ∧ 0 ≤ Sss_vivo2 p) ∧
    (∀ (p : ThreeStateParams), p.PosInVivo →
      rhsThreeState p true (Uss_vivo3 p) (Iss_vivo3 p) (Fss_vivo3 p)
        (ISss_vivo3 p) (Sss_vivo3 p) 0 = (0, 0, 0, 0, 0) ∧
      ISss_vivo3 p + Sss_vivo3 p = p.S_tot ∧
      0 < Uss_vivo3 p ∧ 0 < Iss_vivo3 p ∧ 0 < Fss_vivo3 p ∧
      0 ≤ ISss_vivo3 p ∧ 0 ≤ Sss_vivo3 p) ∧
    -- (1e) VERBATIM ERRATUM 2a (Appendix A1 L649): printed -K_g K_uf fails IC, ODE & limit;
    --      repaired +K_g K_uf satisfies both ODEs and both ICs identically
    (∀ (p : TwoStateParams) (U0 F0 t : ℝ), p.PosInVivo →
      vivo2AnalyticF_printed p U0 F0 0 = F0 - 2 * p.K_g * p.K_uf ∧
      vivo2AnalyticU p U0 F0 0 = U0 ∧
      vivo2AnalyticF_repaired p U0 F0 0 = F0 ∧
      HasDerivAt (vivo2AnalyticU p U0 F0)
        (-p.k_uf_p * vivo2AnalyticU p U0 F0 t + p.k_uf_m * vivo2AnalyticF_repaired p U0 F0 t -
          p.k_g_m * vivo2AnalyticU p U0 F0 t + p.k_g_p) t ∧
      HasDerivAt (vivo2AnalyticF_repaired p U0 F0)
        (p.k_uf_p * vivo2AnalyticU p U0 F0 t - p.k_uf_m * vivo2AnalyticF_repaired p U0 F0 t) t ∧
      HasDerivAt (vivo2AnalyticF_printed p U0 F0)
        (p.k_uf_p * vivo2AnalyticU p U0 F0 t - p.k_uf_m * vivo2AnalyticF_printed p U0 F0 t -
          2 * p.k_uf_p * p.K_g) t ∧
      vivo2Lam1 p < 0 ∧ vivo2Lam2 p < 0 ∧ 0 < 2 * p.k_uf_p * p.K_g) ∧
    -- (1f) VERBATIM ERRATUM 2b (Appendix A1 L688–712): A_a1_vivo3 has strictly positive Hurwitz
    --      invariants (hence every real eigenvalue lambda < 0), so exp(-lambda*t) blows up and
    --      solves X' = -A X instead of X' = A X
    (∀ (p : ThreeStateParams), p.PosInVivo →
      let d1 := p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m
      let d2 := p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) +
        p.k_if_m * (p.k_ui_p + p.k_ui_m) + p.k_ui_p * p.k_if_p
      let d3 := p.k_g_m * p.k_ui_m * p.k_if_m
      (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A_a1_vivo3 p) =
        lam ^ 3 + d1 * lam ^ 2 + d2 * lam + d3) ∧
      0 < d1 ∧ 0 < d2 ∧ 0 < d3 ∧ 0 < d1 * d2 - d3 ∧
      (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A_a1_vivo3 p) = 0 →
        lam < 0 ∧
        (∀ v : Fin 3 → ℝ, A_a1_vivo3 p *ᵥ v = lam • v →
          (∀ t i, HasDerivAt (fun s => v i * Real.exp (lam * s))
            ((A_a1_vivo3 p *ᵥ (fun j => v j * Real.exp (lam * t))) i) t) ∧
          (∀ t i, HasDerivAt (fun s => v i * Real.exp (-lam * s))
            (-((A_a1_vivo3 p *ᵥ (fun j => v j * Real.exp (-lam * t))) i)) t) ∧
          Tendsto (fun t => Real.exp (-lam * t)) atTop atTop ∧
          Tendsto (fun t => Real.exp (lam * t)) atTop (𝓝 0)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Two-state conservation
    intro p U F FS S u
    simp only [rhsTwoState, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · -- (1a) Three-state conservation
    intro p U I F IS S u
    simp only [rhsThreeState, Bool.false_eq_true, ↓reduceIte, add_zero]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · -- (1b) In-vitro two-state equilibrium
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4, hP, hS⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hkap : 0 < p.kappa1 := by unfold TwoStateParams.kappa1; positivity
    set x := (Real.sqrt ((p.S_tot - p.P_tot + p.kappa1) ^ 2 + 4 * p.kappa1 * p.P_tot) -
      (p.S_tot - p.P_tot + p.kappa1)) / 2
    have hb := pos_quad_root_bounds hkap hP hS
    have hx_pos : 0 < x := hb.1
    have hx_le : x ≤ p.P_tot := hb.2.1
    have hx_sf : 0 ≤ x + p.S_tot - p.P_tot := hb.2.2.1
    have hU_eq : Uss_vitro2 p = x / (1 + p.K_uf) := by
      unfold Uss_vitro2 TwoStateParams.eta1; dsimp [x]; rw [div_div]
    have hF_eq : Fss_vitro2 p = p.K_uf * x / (1 + p.K_uf) := by
      unfold Fss_vitro2; rw [hU_eq]; ring
    have hUF : Uss_vitro2 p + Fss_vitro2 p = x := by
      rw [hU_eq, hF_eq]; field_simp [ne_of_gt (by linarith : 0 < 1 + p.K_uf)]
    have hFS_eq : FSss_vitro2 p = p.P_tot - x := by unfold FSss_vitro2; linarith
    have hS_eq : Sss_vitro2 p = p.S_tot - p.P_tot + x := by unfold Sss_vitro2; linarith
    have hquad : x ^ 2 + (p.S_tot - p.P_tot + p.kappa1) * x - p.kappa1 * p.P_tot = 0 :=
      (pos_quad_root_ident (η := p.S_tot - p.P_tot + p.kappa1) hkap hP).2
    have hbind : p.k_fs_p * Fss_vitro2 p * Sss_vitro2 p - p.k_fs_m * FSss_vitro2 p = 0 := by
      rw [hF_eq, hS_eq, hFS_eq]
      have hquad' : (p.P_tot - x) * p.kappa1 = x * (p.S_tot - p.P_tot + x) := by linarith
      have hKprod : p.k_fs_p * (p.K_uf * x / (1 + p.K_uf)) = p.k_fs_m * x / p.kappa1 := by
        unfold TwoStateParams.kappa1 TwoStateParams.K_fs
        field_simp [ne_of_gt h3, ne_of_gt h4, ne_of_gt hKuf, ne_of_gt (by linarith : 0 < 1 + p.K_uf)]
      rw [hKprod]
      field_simp [ne_of_gt hkap]
      nlinarith
    have hfold : -p.k_uf_p * Uss_vitro2 p + p.k_uf_m * Fss_vitro2 p = 0 := by
      rw [hU_eq, hF_eq]; unfold TwoStateParams.K_uf
      have hden1 : 0 < 1 + p.k_uf_p / p.k_uf_m := by positivity
      field_simp [ne_of_gt h2, ne_of_gt hden1]; ring
    have hrhs : rhsTwoState p false (Uss_vitro2 p) (Fss_vitro2 p) (FSss_vitro2 p)
        (Sss_vitro2 p) 0 = (0, 0, 0, 0) := by
      simp only [rhsTwoState, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact Prod.ext (by linarith) (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
    have hUpos : 0 < Uss_vitro2 p := by rw [hU_eq]; exact div_pos hx_pos (by linarith)
    have hFpos : 0 < Fss_vitro2 p := by unfold Fss_vitro2; positivity
    have hFSnn : 0 ≤ FSss_vitro2 p := by rw [hFS_eq]; linarith
    have hSnn : 0 ≤ Sss_vitro2 p := by rw [hS_eq]; linarith
    have hUle : Uss_vitro2 p ≤ U0_vitro2 p := by
      rw [hU_eq]; unfold U0_vitro2
      have hden : 0 < 1 + p.K_uf := by linarith
      have h1' : x / (1 + p.K_uf) ≤ p.P_tot / (1 + p.K_uf) :=
        div_le_div_of_nonneg_right hx_le (le_of_lt hden)
      simpa [add_comm] using h1'
    have hFSF_eq : FSFss_vitro2 p = p.P_tot - Uss_vitro2 p := by
      unfold FSFss_vitro2 FSss_vitro2; ring
    have hF0_le : F0_vitro2 p ≤ FSFss_vitro2 p := by
      have hsum : U0_vitro2 p + F0_vitro2 p = p.P_tot := by
        unfold U0_vitro2 F0_vitro2
        field_simp [ne_of_gt (by linarith : 0 < p.K_uf + 1)]; ring
      linarith
    refine ⟨hrhs, by linarith, by linarith, hUpos, hFpos, hFSnn, hSnn, hUle, hF0_le,
      by linarith, ?_⟩
    intro hS0
    have hxP : x = p.P_tot := hb.2.2.2 hS0
    have hU0 : Uss_vitro2 p = U0_vitro2 p := by
      rw [hU_eq, hxP]; unfold U0_vitro2; ring
    refine ⟨hU0, ?_⟩
    rw [hFSF_eq, hU0]; unfold U0_vitro2 F0_vitro2
    field_simp [ne_of_gt (by linarith : 0 < p.K_uf + 1)]; ring
  · -- (1c) In-vitro three-state equilibrium
    exact vitro3_equilibrium_proof
  · -- (1d) In-vivo two-state equilibrium
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, hS⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hKg : 0 < p.K_g := div_pos h5 h6
    have hden : 0 < 1 + p.K_fs * p.K_uf * p.K_g := by positivity
    have h1' : -p.k_uf_p * Uss_vivo2 p + p.k_uf_m * Fss_vivo2 p = 0 := by
      unfold Uss_vivo2 Fss_vivo2 TwoStateParams.K_uf
      field_simp [ne_of_gt h2]; ring
    have h2' : -p.k_g_m * Uss_vivo2 p + p.k_g_p = 0 := by
      unfold Uss_vivo2 TwoStateParams.K_g
      field_simp [ne_of_gt h6]; ring
    have h3' : p.k_fs_p * Fss_vivo2 p * Sss_vivo2 p - p.k_fs_m * FSss_vivo2 p = 0 := by
      unfold Fss_vivo2 Sss_vivo2 FSss_vivo2 TwoStateParams.K_fs
      field_simp [ne_of_gt h4, ne_of_gt hden]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rhsTwoState, ↓reduceIte, add_zero]
      exact Prod.ext (by linarith) (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith)))
    · unfold FSss_vivo2 Sss_vivo2
      field_simp [ne_of_gt hden]; ring
    · unfold Uss_vivo2; exact hKg
    · unfold Fss_vivo2; positivity
    · unfold FSss_vivo2; positivity
    · unfold Sss_vivo2; positivity
  · -- (1d) In-vivo three-state equilibrium
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, hS⟩
    have hKui : 0 < p.K_ui := div_pos h1 h2
    have hKif : 0 < p.K_if := div_pos h3 h4
    have hKis : 0 < p.K_is := div_pos h5 h6
    have hKg : 0 < p.K_g := div_pos h7 h8
    have hden : 0 < 1 + p.K_is * p.K_ui * p.K_g := by positivity
    have h1' : -p.k_ui_p * Uss_vivo3 p + p.k_ui_m * Iss_vivo3 p = 0 := by
      unfold Uss_vivo3 Iss_vivo3 ThreeStateParams.K_ui
      field_simp [ne_of_gt h2]; ring
    have h2' : p.k_if_p * Iss_vivo3 p - p.k_if_m * Fss_vivo3 p = 0 := by
      unfold Iss_vivo3 Fss_vivo3 ThreeStateParams.K_if
      field_simp [ne_of_gt h4]; ring
    have h3' : -p.k_g_m * Uss_vivo3 p + p.k_g_p = 0 := by
      unfold Uss_vivo3 ThreeStateParams.K_g
      field_simp [ne_of_gt h8]; ring
    have h4' : p.k_is_p * Iss_vivo3 p * Sss_vivo3 p - p.k_is_m * ISss_vivo3 p = 0 := by
      unfold Iss_vivo3 Sss_vivo3 ISss_vivo3 ThreeStateParams.K_is
      field_simp [ne_of_gt h6, ne_of_gt hden]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [rhsThreeState, ↓reduceIte, add_zero]
      exact Prod.ext (by linarith) (Prod.ext (by linarith)
        (Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))))
    · unfold ISss_vivo3 Sss_vivo3
      field_simp [ne_of_gt hden]; ring
    · unfold Uss_vivo3; exact hKg
    · unfold Iss_vivo3; positivity
    · unfold Fss_vivo3; positivity
    · unfold ISss_vivo3; positivity
    · unfold Sss_vivo3; positivity
  · -- (1e) VERBATIM ERRATUM 2a (Appendix A1 L649)
    intro p U0 F0 t hp
    rcases hp with ⟨h1, h2, _, _, h5, h6, _⟩
    have hdisc_pos : 0 < vivo2Disc p := by
      unfold vivo2Disc
      have : (p.k_uf_p + p.k_uf_m + p.k_g_m) ^ 2 - 4 * p.k_uf_m * p.k_g_m =
          (p.k_uf_m - p.k_g_m) ^ 2 + p.k_uf_p ^ 2 + 2 * p.k_uf_p * (p.k_uf_m + p.k_g_m) := by ring
      nlinarith
    have hrt_pos : 0 < Real.sqrt (vivo2Disc p) := Real.sqrt_pos.mpr hdisc_pos
    have hsq : Real.sqrt (vivo2Disc p) ^ 2 = vivo2Disc p := Real.sq_sqrt (le_of_lt hdisc_pos)
    have hrt_lt : Real.sqrt (vivo2Disc p) < p.k_uf_p + p.k_uf_m + p.k_g_m := by
      have hsq_lt : Real.sqrt (vivo2Disc p) ^ 2 < (p.k_uf_p + p.k_uf_m + p.k_g_m) ^ 2 := by
        rw [hsq]; unfold vivo2Disc; nlinarith
      nlinarith [Real.sqrt_nonneg (vivo2Disc p)]
    have hl1_neg : vivo2Lam1 p < 0 := by unfold vivo2Lam1; linarith
    have hl2_neg : vivo2Lam2 p < 0 := by unfold vivo2Lam2; linarith
    have hldiff : vivo2Lam1 p - vivo2Lam2 p ≠ 0 := by unfold vivo2Lam1 vivo2Lam2; linarith
    have hlsum : vivo2Lam1 p + vivo2Lam2 p = -(p.k_uf_p + p.k_uf_m + p.k_g_m) := by
      unfold vivo2Lam1 vivo2Lam2; ring
    have hlprod : vivo2Lam1 p * vivo2Lam2 p = p.k_uf_m * p.k_g_m := by
      unfold vivo2Lam1 vivo2Lam2
      have hsq' : Real.sqrt (vivo2Disc p) ^ 2 =
          (p.k_uf_p + p.k_uf_m + p.k_g_m) ^ 2 - 4 * p.k_uf_m * p.k_g_m := by
        simpa [vivo2Disc] using hsq
      nlinarith
    set l1 := vivo2Lam1 p
    set l2 := vivo2Lam2 p
    set D1 := U0 - p.K_g
    set D2 := F0 - p.K_g * p.K_uf
    set C11 := (p.k_uf_m * D2 - (p.k_uf_p + p.k_g_m + l2) * D1) / (l1 - l2)
    set C12 := (-p.k_uf_m * D2 + (p.k_uf_p + p.k_g_m + l1) * D1) / (l1 - l2)
    set C21 := (p.k_uf_p * D1 + (p.k_uf_p + p.k_g_m + l1) * D2) / (l1 - l2)
    set C22 := (-p.k_uf_p * D1 - (p.k_uf_p + p.k_g_m + l2) * D2) / (l1 - l2)
    have hU_fn : vivo2AnalyticU p U0 F0 =
        fun s => C11 * Real.exp (l1 * s) + C12 * Real.exp (l2 * s) + p.K_g := by
      ext s; rfl
    have hFrep_fn : vivo2AnalyticF_repaired p U0 F0 =
        fun s => C21 * Real.exp (l1 * s) + C22 * Real.exp (l2 * s) + p.K_g * p.K_uf := by
      ext s; rfl
    have hU0 : vivo2AnalyticU p U0 F0 0 = U0 := by
      rw [hU_fn]; simp only [mul_zero, Real.exp_zero, mul_one]
      dsimp [C11, C12, D1, D2]; field_simp [hldiff]; ring
    have hFrep0 : vivo2AnalyticF_repaired p U0 F0 0 = F0 := by
      rw [hFrep_fn]; simp only [mul_zero, Real.exp_zero, mul_one]
      dsimp [C21, C22, D1, D2]; field_simp [hldiff]; ring
    have hFpr0 : vivo2AnalyticF_printed p U0 F0 0 = F0 - 2 * p.K_g * p.K_uf := by
      have hdiff : vivo2AnalyticF_printed p U0 F0 0 =
          vivo2AnalyticF_repaired p U0 F0 0 - 2 * p.K_g * p.K_uf := by
        unfold vivo2AnalyticF_printed vivo2AnalyticF_repaired; ring
      rw [hdiff, hFrep0]
    have hdU : HasDerivAt (vivo2AnalyticU p U0 F0)
        (C11 * (l1 * Real.exp (l1 * t)) + C12 * (l2 * Real.exp (l2 * t))) t := by
      rw [hU_fn]
      exact (((hasDerivAt_exp_mul l1 t).const_mul C11).add
        ((hasDerivAt_exp_mul l2 t).const_mul C12)).add_const p.K_g
    have hdFrep : HasDerivAt (vivo2AnalyticF_repaired p U0 F0)
        (C21 * (l1 * Real.exp (l1 * t)) + C22 * (l2 * Real.exp (l2 * t))) t := by
      rw [hFrep_fn]
      exact (((hasDerivAt_exp_mul l1 t).const_mul C21).add
        ((hasDerivAt_exp_mul l2 t).const_mul C22)).add_const (p.K_g * p.K_uf)
    have hcoeffs := vivo2_eigen_coeffs (D1 := D1) (D2 := D2) hldiff hlsum hlprod
    have hbalU : -(p.k_uf_p + p.k_g_m) * p.K_g + p.k_uf_m * (p.K_g * p.K_uf) + p.k_g_p = 0 := by
      unfold TwoStateParams.K_uf TwoStateParams.K_g
      field_simp [ne_of_gt h2, ne_of_gt h6]; ring
    have hbalF : p.k_uf_p * p.K_g - p.k_uf_m * (p.K_g * p.K_uf) = 0 := by
      unfold TwoStateParams.K_uf; field_simp [ne_of_gt h2]; ring
    have hdU' : HasDerivAt (vivo2AnalyticU p U0 F0)
        (-p.k_uf_p * vivo2AnalyticU p U0 F0 t + p.k_uf_m * vivo2AnalyticF_repaired p U0 F0 t -
          p.k_g_m * vivo2AnalyticU p U0 F0 t + p.k_g_p) t := by
      convert hdU using 1
      rw [hU_fn, hFrep_fn]
      linear_combination -Real.exp (l1 * t) * hcoeffs.1 - Real.exp (l2 * t) * hcoeffs.2.1 + hbalU
    have hdFrep' : HasDerivAt (vivo2AnalyticF_repaired p U0 F0)
        (p.k_uf_p * vivo2AnalyticU p U0 F0 t - p.k_uf_m * vivo2AnalyticF_repaired p U0 F0 t) t := by
      convert hdFrep using 1
      rw [hU_fn, hFrep_fn]
      linear_combination -Real.exp (l1 * t) * hcoeffs.2.2.1 - Real.exp (l2 * t) * hcoeffs.2.2.2 + hbalF
    have hdFpr' : HasDerivAt (vivo2AnalyticF_printed p U0 F0)
        (p.k_uf_p * vivo2AnalyticU p U0 F0 t - p.k_uf_m * vivo2AnalyticF_printed p U0 F0 t -
          2 * p.k_uf_p * p.K_g) t := by
      have hfn : vivo2AnalyticF_printed p U0 F0 =
          fun s => vivo2AnalyticF_repaired p U0 F0 s - 2 * p.K_g * p.K_uf := by
        ext s; unfold vivo2AnalyticF_printed vivo2AnalyticF_repaired; ring
      rw [hfn]
      refine (hdFrep'.sub_const (2 * p.K_g * p.K_uf)).congr_deriv ?_
      have hmul : p.k_uf_m * (2 * p.K_g * p.K_uf) = 2 * p.k_uf_p * p.K_g := by
        unfold TwoStateParams.K_uf; field_simp [ne_of_gt h2]
      dsimp only
      linarith
    have hKg_pos : 0 < p.K_g := div_pos h5 h6
    exact ⟨hFpr0, hU0, hFrep0, hdU', hdFrep', hdFpr', hl1_neg, hl2_neg, by positivity⟩
  · -- (1f) VERBATIM ERRATUM 2b (Appendix A1 L688–712)
    intro p hp
    rcases hp with ⟨h1, h2, h3, h4, _, _, _, h8, _⟩
    dsimp only
    have hdet : ∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A_a1_vivo3 p) =
        lam ^ 3 + (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m) * lam ^ 2 +
        (p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) + p.k_if_m * (p.k_ui_p + p.k_ui_m) +
          p.k_ui_p * p.k_if_p) * lam +
        p.k_g_m * p.k_ui_m * p.k_if_m := by
      intro lam
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [A_a1_vivo3]; ring
    have hd1 : 0 < p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m := by positivity
    have hd2 : 0 < p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) +
        p.k_if_m * (p.k_ui_p + p.k_ui_m) + p.k_ui_p * p.k_if_p := by positivity
    have hd3 : 0 < p.k_g_m * p.k_ui_m * p.k_if_m := by positivity
    have hD2 : 0 < (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m) *
        (p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) + p.k_if_m * (p.k_ui_p + p.k_ui_m) +
          p.k_ui_p * p.k_if_p) - p.k_g_m * p.k_ui_m * p.k_if_m := by
      have hid : (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m) *
          (p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) + p.k_if_m * (p.k_ui_p + p.k_ui_m) +
            p.k_ui_p * p.k_if_p) - p.k_g_m * p.k_ui_m * p.k_if_m =
          (p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m) *
            (p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) + p.k_if_m * (p.k_ui_p + p.k_ui_m) +
              p.k_ui_p * p.k_if_p) +
          p.k_g_m * (p.k_g_m * (p.k_ui_m + p.k_if_p + p.k_if_m) +
            p.k_if_m * p.k_ui_p + p.k_ui_p * p.k_if_p) := by ring
      rw [hid]; positivity
    refine ⟨hdet, hd1, hd2, hd3, hD2, ?_⟩
    intro lam hchar
    rw [hdet] at hchar
    have hlam_neg : lam < 0 := by
      by_contra hge
      push Not at hge
      nlinarith [sq_nonneg lam, mul_nonneg (sq_nonneg lam) hge]
    refine ⟨hlam_neg, ?_⟩
    intro v hv
    have hmul_scale : ∀ (c : ℝ) (i : Fin 3),
        (A_a1_vivo3 p *ᵥ (fun j => v j * c)) i = lam * (v i * c) := by
      intro c i
      have hi : (A_a1_vivo3 p *ᵥ v) i = lam * v i := by
        simpa [Pi.smul_apply, smul_eq_mul] using congr_fun hv i
      have hvec : (fun j => v j * c) = c • v := by ext j; simp [Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hi]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t i
      exact ((hasDerivAt_exp_mul lam t).const_mul (v i)).congr_deriv (by
        rw [hmul_scale]; ring)
    · intro t i
      exact ((hasDerivAt_exp_mul (-lam) t).const_mul (v i)).congr_deriv (by
        rw [hmul_scale]; ring)
    · exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith : 0 < -lam))
    · exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hlam_neg)

/-! ### Suite 2: Full Routh-Hurwitz Local Asymptotic Stability & Verbatim Erratum 3 (Table 1, App. A2) -/

/-- **Suite 2 (`solution_stability_routh_hurwitz_and_erratum3`)**:
    1. **In-vitro two-state repaired Jacobian & Verbatim Erratum 3a (L764, L771)**:
       `tr(J_2^true) < 0` and `det(J_2^true) > 0` for all positive rates and `F_ss, S_ss >= 0`;
       printed `J_2^printed` differs in `(2,2)` by `k_fs^+ (U_ss - S_ss)`, producing nonzero trace
       and determinant errors even at `S_tot = 0` (`S_ss = 0 < U_ss`).
    2. **In-vitro three-state COMPLETE 3D Routh-Hurwitz proof** (omitted from Appendix A2 despite
       Table 1 L298): exact characteristic polynomial and `b1, b2, b3, b1*b2 - b3 > 0`.
    3. **In-vivo two-state COMPLETE 3D Routh-Hurwitz proof** (replacing `*` in Table 1 L309):
       exact characteristic polynomial matching L855–859 and `a1, a2, a3, a1*a2 - a3 > 0`.
    4. **In-vivo three-state COMPLETE 4D Routh-Hurwitz proof & Verbatim Erratum 3b (L924)**:
       exact 4x4 characteristic polynomial with repaired `c3_vivo3_true`, strict positivity of all
       4 Hurwitz minors `c1, c2, c3_true, c4, Delta2, Delta3 > 0`, and exact algebraic discrepancy
       `c3_true - c3_printed = k_if^+ (k_ui^+ - k_if^-) (k_is^- + k_is^+ I_ss)` (nonzero on
       `witnessThreeState`). -/
theorem solution_stability_routh_hurwitz_and_erratum3 :
    -- (2a) In-vitro two-state repaired Jacobian + Verbatim Erratum 3a
    (∀ (p : TwoStateParams) (U_ss F_ss S_ss : ℝ),
      p.PosInVitro → 0 < U_ss → 0 ≤ F_ss → 0 ≤ S_ss →
      Matrix.trace (jacVitro2_true p F_ss S_ss) < 0 ∧
      0 < Matrix.det (jacVitro2_true p F_ss S_ss) ∧
      (jacVitro2_true p F_ss S_ss 1 1 - jacVitro2_printed p U_ss F_ss 1 1 =
        p.k_fs_p * (U_ss - S_ss)) ∧
      (S_ss = 0 →
        Matrix.trace (jacVitro2_true p F_ss 0) - Matrix.trace (jacVitro2_printed p U_ss F_ss) =
          p.k_fs_p * U_ss ∧
        Matrix.det (jacVitro2_printed p U_ss F_ss) - Matrix.det (jacVitro2_true p F_ss 0) =
          p.k_uf_p * p.k_fs_p * U_ss ∧
        0 < p.k_fs_p * U_ss)) ∧
    -- (2b) In-vitro three-state COMPLETE 3D Routh-Hurwitz proof (gap filled from App. A2)
    (∀ (p : ThreeStateParams) (I_ss S_ss : ℝ),
      p.PosInVitro → 0 ≤ I_ss → 0 ≤ S_ss →
      (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacVitro3_true p I_ss S_ss) =
        lam ^ 3 + b1_vitro3 p I_ss S_ss * lam ^ 2 +
        b2_vitro3 p I_ss S_ss * lam + b3_vitro3 p I_ss S_ss) ∧
      0 < b1_vitro3 p I_ss S_ss ∧
      0 < b2_vitro3 p I_ss S_ss ∧
      0 < b3_vitro3 p I_ss S_ss ∧
      0 < b1_vitro3 p I_ss S_ss * b2_vitro3 p I_ss S_ss - b3_vitro3 p I_ss S_ss) ∧
    -- (2c) In-vivo two-state COMPLETE 3D Routh-Hurwitz proof (Table 1 L309 `*`)
    (∀ (p : TwoStateParams) (F_ss S_ss : ℝ),
      p.PosInVivo → 0 ≤ F_ss → 0 ≤ S_ss →
      (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacVivo2 p F_ss S_ss) =
        lam ^ 3 + a1_vivo2 p F_ss S_ss * lam ^ 2 +
        a2_vivo2 p F_ss S_ss * lam + a3_vivo2 p F_ss) ∧
      0 < a1_vivo2 p F_ss S_ss ∧
      0 < a2_vivo2 p F_ss S_ss ∧
      0 < a3_vivo2 p F_ss ∧
      0 < a1_vivo2 p F_ss S_ss * a2_vivo2 p F_ss S_ss - a3_vivo2 p F_ss) ∧
    -- (2d) In-vivo three-state COMPLETE 4D Routh-Hurwitz proof + Verbatim Erratum 3b (L924)
    (∀ (p : ThreeStateParams) (I_ss S_ss : ℝ),
      p.PosInVivo → 0 ≤ I_ss → 0 ≤ S_ss →
      (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jacVivo3 p I_ss S_ss) =
        lam ^ 4 + c1_vivo3 p I_ss S_ss * lam ^ 3 + c2_vivo3 p I_ss S_ss * lam ^ 2 +
        c3_vivo3_true p I_ss S_ss * lam + c4_vivo3 p I_ss) ∧
      0 < c1_vivo3 p I_ss S_ss ∧
      0 < c2_vivo3 p I_ss S_ss ∧
      0 < c3_vivo3_true p I_ss S_ss ∧
      0 < c4_vivo3 p I_ss ∧
      0 < c1_vivo3 p I_ss S_ss * c2_vivo3 p I_ss S_ss - c3_vivo3_true p I_ss S_ss ∧
      0 < c1_vivo3 p I_ss S_ss * c2_vivo3 p I_ss S_ss * c3_vivo3_true p I_ss S_ss -
        (c3_vivo3_true p I_ss S_ss) ^ 2 - (c1_vivo3 p I_ss S_ss) ^ 2 * c4_vivo3 p I_ss ∧
      c3_vivo3_true p I_ss S_ss - c3_vivo3_printed p I_ss S_ss =
        p.k_if_p * (p.k_ui_p - p.k_if_m) * (p.k_is_m + p.k_is_p * I_ss)) ∧
    -- Concrete witness for Erratum 3b on witnessThreeState (I_ss = 1/2, S_ss = 1/3)
    (c3_vivo3_true witnessThreeState ((1 : ℝ) / 2) ((1 : ℝ) / 3) -
      c3_vivo3_printed witnessThreeState ((1 : ℝ) / 2) ((1 : ℝ) / 3) = -27) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (2a) In-vitro 2-state
    intro p U_ss F_ss S_ss hp hU hF hS
    rcases hp with ⟨h1, h2, h3, h4, _, _⟩
    have htr : Matrix.trace (jacVitro2_true p F_ss S_ss) =
        -(p.k_uf_p + p.k_uf_m + p.k_fs_m + p.k_fs_p * F_ss + p.k_fs_p * S_ss) := by
      simp [jacVitro2_true, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have hdet : Matrix.det (jacVitro2_true p F_ss S_ss) =
        (p.k_uf_p + p.k_uf_m) * (p.k_fs_m + p.k_fs_p * F_ss) + p.k_uf_p * p.k_fs_p * S_ss := by
      rw [Matrix.det_fin_two]; simp [jacVitro2_true]; ring
    refine ⟨by rw [htr]; nlinarith, by rw [hdet]; positivity, ?_, ?_⟩
    · simp [jacVitro2_true, jacVitro2_printed]; ring
    · intro _
      refine ⟨?_, ?_, by positivity⟩
      · simp [jacVitro2_true, jacVitro2_printed, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      · rw [Matrix.det_fin_two, Matrix.det_fin_two]
        simp [jacVitro2_true, jacVitro2_printed]; ring
  · -- (2b) In-vitro 3-state 3D Routh-Hurwitz
    intro p I_ss S_ss hp hI hS
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, _, _⟩
    have hdet : ∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacVitro3_true p I_ss S_ss) =
        lam ^ 3 + b1_vitro3 p I_ss S_ss * lam ^ 2 +
        b2_vitro3 p I_ss S_ss * lam + b3_vitro3 p I_ss S_ss := by
      intro lam
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [jacVitro3_true, b1_vitro3, b2_vitro3, b3_vitro3]; ring
    set v := p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m
    set r := p.k_ui_p + p.k_if_m
    set Q := p.k_if_m * p.k_ui_m + p.k_if_m * p.k_ui_p + p.k_if_p * p.k_ui_p
    set m := p.k_is_m + p.k_is_p * I_ss
    set s := p.k_is_p * S_ss
    have hv : 0 < v := by positivity
    have hr : 0 < r := by positivity
    have hQ : 0 < Q := by positivity
    have hm : 0 < m := by positivity
    have hs : 0 ≤ s := by positivity
    have hb1 : b1_vitro3 p I_ss S_ss = v + m + s := by unfold b1_vitro3; dsimp [v, m, s]; ring
    have hb2 : b2_vitro3 p I_ss S_ss = Q + m * v + s * r := by
      unfold b2_vitro3; dsimp [v, r, Q, m, s]; ring
    have hb3 : b3_vitro3 p I_ss S_ss = m * Q + s * p.k_if_m * p.k_ui_p := by
      unfold b3_vitro3; dsimp [Q, m, s]
    have hD2 : b1_vitro3 p I_ss S_ss * b2_vitro3 p I_ss S_ss - b3_vitro3 p I_ss S_ss =
        v * Q + m ^ 2 * v + m * v ^ 2 + s * Q + s * m * (v + r) + s ^ 2 * r +
        s * (v * r - p.k_if_m * p.k_ui_p) := by
      rw [hb1, hb2, hb3]; ring
    have hvr : 0 < v * r - p.k_if_m * p.k_ui_p := by
      have hid : v * r - p.k_if_m * p.k_ui_p =
          p.k_ui_p ^ 2 + p.k_if_m ^ 2 + p.k_if_m * p.k_ui_p +
          (p.k_ui_m + p.k_if_p) * (p.k_ui_p + p.k_if_m) := by dsimp [v, r]; ring
      rw [hid]; positivity
    exact ⟨hdet, by rw [hb1]; positivity, by rw [hb2]; positivity, by rw [hb3]; positivity,
      by rw [hD2]; positivity⟩
  · -- (2c) In-vivo 2-state 3D Routh-Hurwitz
    intro p F_ss S_ss hp hF hS
    rcases hp with ⟨h1, h2, h3, h4, _, h6, _⟩
    have hdet : ∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) - jacVivo2 p F_ss S_ss) =
        lam ^ 3 + a1_vivo2 p F_ss S_ss * lam ^ 2 +
        a2_vivo2 p F_ss S_ss * lam + a3_vivo2 p F_ss := by
      intro lam
      rw [Matrix.det_fin_three]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      simp [jacVivo2, a1_vivo2, a2_vivo2, a3_vivo2]; ring
    set m := p.k_fs_m + p.k_fs_p * F_ss
    set s := p.k_fs_p * S_ss
    have hm : 0 < m := by positivity
    have hs : 0 ≤ s := by positivity
    have ha1 : a1_vivo2 p F_ss S_ss = p.k_uf_p + p.k_uf_m + p.k_g_m + m + s := by
      unfold a1_vivo2; dsimp [m, s]; ring
    have ha2 : a2_vivo2 p F_ss S_ss =
        p.k_g_m * p.k_uf_m + (p.k_uf_p + p.k_uf_m + p.k_g_m) * m + (p.k_uf_p + p.k_g_m) * s := by
      unfold a2_vivo2; dsimp [m, s]; ring
    have ha3 : a3_vivo2 p F_ss = p.k_uf_m * p.k_g_m * m := by
      unfold a3_vivo2; dsimp [m]; ring
    have hD2 : a1_vivo2 p F_ss S_ss * a2_vivo2 p F_ss S_ss - a3_vivo2 p F_ss =
        (p.k_uf_p + p.k_uf_m + p.k_g_m + s) * (p.k_g_m * p.k_uf_m) +
        (p.k_uf_p + p.k_uf_m + p.k_g_m + m + s) *
          ((p.k_uf_p + p.k_uf_m + p.k_g_m) * m + (p.k_uf_p + p.k_g_m) * s) := by
      rw [ha1, ha2, ha3]; ring
    exact ⟨hdet, by rw [ha1]; positivity, by rw [ha2]; positivity, by rw [ha3]; positivity,
      by rw [hD2]; positivity⟩
  · -- (2d) In-vivo 3-state 4D Routh-Hurwitz + Verbatim Erratum 3b
    intro p I_ss S_ss hp hI hS
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, _, h8, _⟩
    have hdet : ∀ lam : ℝ,
        Matrix.det (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - jacVivo3 p I_ss S_ss) =
        lam ^ 4 + c1_vivo3 p I_ss S_ss * lam ^ 3 + c2_vivo3 p I_ss S_ss * lam ^ 2 +
        c3_vivo3_true p I_ss S_ss * lam + c4_vivo3 p I_ss := by
      intro lam
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.succAbove]
      simp [jacVivo3, c1_vivo3, c2_vivo3, c3_vivo3_true, c4_vivo3]
      ring
    set v := p.k_ui_p + p.k_ui_m + p.k_if_p + p.k_if_m + p.k_g_m
    set r := p.k_ui_p + p.k_if_m + p.k_g_m
    set Q2 := p.k_if_m * (p.k_ui_p + p.k_ui_m) + p.k_ui_p * p.k_if_p +
      p.k_g_m * (p.k_ui_m + p.k_if_m + p.k_if_p)
    set Q3 := p.k_ui_m * p.k_if_m * p.k_g_m
    set e := p.k_if_m * (p.k_ui_p + p.k_g_m)
    set m := p.k_is_m + p.k_is_p * I_ss
    set s := p.k_is_p * S_ss
    have hv : 0 < v := by positivity
    have hr : 0 < r := by positivity
    have hQ2 : 0 < Q2 := by positivity
    have hQ3 : 0 < Q3 := by positivity
    have he : 0 < e := by positivity
    have hm : 0 < m := by positivity
    have hs : 0 ≤ s := by positivity
    have hQ2_gt_e : 0 < Q2 - e := by
      have hid : Q2 - e = p.k_if_m * p.k_ui_m + p.k_ui_p * p.k_if_p +
          p.k_g_m * (p.k_ui_m + p.k_if_p) := by dsimp [Q2, e]; ring
      rw [hid]; positivity
    have hQ2r_gt_2Q3 : 0 < Q2 * r - 2 * Q3 := by
      have hid : Q2 * r - 2 * Q3 =
          (p.k_if_m * p.k_ui_p + p.k_ui_p * p.k_if_p + p.k_g_m * (p.k_if_m + p.k_if_p)) * r +
          p.k_if_m * p.k_ui_m * (p.k_ui_p + p.k_if_m) +
          p.k_g_m * p.k_ui_m * (p.k_ui_p + p.k_g_m) := by dsimp [Q2, Q3, r]; ring
      rw [hid]; positivity
    have hv_gt_r : 0 < v - r := by
      have hid : v - r = p.k_ui_m + p.k_if_p := by dsimp [v, r]; ring
      rw [hid]; positivity
    have hQ2r_gt_Q3 : 0 < Q2 * r - Q3 := by linarith
    have hQ2v_gt_2Q3 : 0 < Q2 * v - 2 * Q3 := by nlinarith
    have hQ2v_gt_Q3 : 0 < Q2 * v - Q3 := by linarith
    have hc1 : c1_vivo3 p I_ss S_ss = v + s + m := by unfold c1_vivo3; dsimp [v, m, s]; ring
    have hc2 : c2_vivo3 p I_ss S_ss = Q2 + s * r + m * v := by
      unfold c2_vivo3; dsimp [v, r, Q2, m, s]; ring
    have hc3 : c3_vivo3_true p I_ss S_ss = Q3 + s * e + m * Q2 := by
      unfold c3_vivo3_true; dsimp [Q2, Q3, e, m, s]; ring
    have hc4 : c4_vivo3 p I_ss = m * Q3 := by unfold c4_vivo3; dsimp [Q3, m]; ring
    have hD2 : c1_vivo3 p I_ss S_ss * c2_vivo3 p I_ss S_ss - c3_vivo3_true p I_ss S_ss =
        (Q2 * v - Q3) + m * (v ^ 2 + m * v) +
        s * ((Q2 - e) + v * r + s * r + m * (v + r)) := by
      rw [hc1, hc2, hc3]; ring
    have hD3 : c1_vivo3 p I_ss S_ss * c2_vivo3 p I_ss S_ss * c3_vivo3_true p I_ss S_ss -
        (c3_vivo3_true p I_ss S_ss) ^ 2 -
        (c1_vivo3 p I_ss S_ss) ^ 2 * c4_vivo3 p I_ss =
        m ^ 3 * (Q2 * v - Q3) +
        m ^ 2 * s * ((Q2 * r - Q3) + (Q2 * v - Q3) + e * v) +
        m ^ 2 * v * (Q2 * v - Q3) +
        m * s ^ 2 * ((Q2 * r - Q3) + e * r + e * v) +
        m * s * (Q2 * (Q2 - e) + v * (Q2 * r - Q3) + Q3 * r + e * v ^ 2) +
        m * Q2 * (Q2 * v - Q3) +
        s ^ 3 * (e * r) +
        s ^ 2 * (e * (Q2 - e) + Q3 * r + e * r * v) +
        s * (Q2 * Q3 + e * (Q2 * v - 2 * Q3) + Q3 * r * v) +
        Q3 * (Q2 * v - Q3) := by
      rw [hc1, hc2, hc3, hc4]
      exact routh_hurwitz_4d_delta3_ident v r Q2 Q3 e m s
    have herr3b : c3_vivo3_true p I_ss S_ss - c3_vivo3_printed p I_ss S_ss =
        p.k_if_p * (p.k_ui_p - p.k_if_m) * (p.k_is_m + p.k_is_p * I_ss) := by
      unfold c3_vivo3_true c3_vivo3_printed; ring
    exact ⟨hdet, by rw [hc1]; positivity, by rw [hc2]; positivity, by rw [hc3]; positivity,
      by rw [hc4]; positivity, by rw [hD2]; positivity, by rw [hD3]; positivity, herr3b⟩
  · -- Concrete witness for Erratum 3b
    unfold c3_vivo3_true c3_vivo3_printed witnessThreeState; norm_num

/-! ### Suite 3: Steady-State Dosage Inversion `S_expected(gamma)` & Capacity Contrast (Table 2, App. B) -/

/-- **Suite 3 (`solution_dosage_fold_inversion_and_bounds`)**:
    1. In-vitro two-state exact dosage inversion: for every `0 <= gamma < 1 / K_uf`, setting
       `S_tot = S_expected_vitro2 p gamma` yields `[FSF]^ss = (1 + gamma) [FSF]_0^ss` identically,
       satisfies strict monotonicity in `gamma`, exceeds the linear asymptote `P_tot * K_uf * gamma`
       with exact relative excess `kappa_1 / (P_tot * (1 - K_uf * gamma))`.
    2. In-vitro three-state exact dosage inversion via `K_uf_tilde` and repaired `kappa_2`: for
       every `0 <= gamma < 1 / K_uf_tilde`, `S_tot = S_expected_vitro3 p gamma` recovers
       `[ISI]^ss = (1 + gamma) [ISI]_0^ss` identically.
    3. In-vivo two-state and three-state exact linear dosage inversion for ALL `gamma >= 0` (no
       finite fold ceiling in open systems). -/
theorem solution_dosage_fold_inversion_and_bounds :
    -- (3a) In-vitro two-state exact inversion, monotonicity & exact relative linear-approx error
    (∀ (p : TwoStateParams) (γ : ℝ),
      p.PosInVitro → 0 ≤ γ → p.K_uf * γ < 1 →
      let p' : TwoStateParams := { p with S_tot := S_expected_vitro2 p γ }
      0 ≤ S_expected_vitro2 p γ ∧
      FSFss_vitro2 p' = (1 + γ) * F0_vitro2 p ∧
      (FSFss_vitro2 p' - F0_vitro2 p) / F0_vitro2 p = γ ∧
      p.P_tot * p.K_uf * γ ≤ S_expected_vitro2 p γ ∧
      (0 < γ →
        (S_expected_vitro2 p γ - p.P_tot * p.K_uf * γ) / (p.P_tot * p.K_uf * γ) =
          p.kappa1 / (p.P_tot * (1 - p.K_uf * γ)))) ∧
    -- Strict monotonicity of S_expected_vitro2 on [0, 1/K_uf)
    (∀ (p : TwoStateParams) (γ₁ γ₂ : ℝ),
      p.PosInVitro → 0 ≤ γ₁ → γ₁ < γ₂ → p.K_uf * γ₂ < 1 →
      S_expected_vitro2 p γ₁ < S_expected_vitro2 p γ₂) ∧
    -- (3b) In-vitro three-state exact inversion via K_uf_tilde & repaired kappa_2
    (∀ (p : ThreeStateParams) (γ : ℝ),
      p.PosInVitro → 0 ≤ γ → p.K_uf_tilde * γ < 1 →
      let p' : ThreeStateParams := { p with S_tot := S_expected_vitro3 p γ }
      0 ≤ S_expected_vitro3 p γ ∧
      ISIss_vitro3 p' = (1 + γ) * I0_vitro3 p ∧
      (ISIss_vitro3 p' - I0_vitro3 p) / I0_vitro3 p = γ) ∧
    -- (3c) In-vivo two-state & three-state unbounded linear inversion for all gamma >= 0
    (∀ (p : TwoStateParams) (γ : ℝ),
      p.PosInVivo → 0 ≤ γ →
      let p' : TwoStateParams := { p with S_tot := S_expected_vivo2 p γ }
      0 ≤ S_expected_vivo2 p γ ∧
      FSFss_vivo2 p' = (1 + γ) * Fss_vivo2 p ∧
      (FSFss_vivo2 p' - Fss_vivo2 p) / Fss_vivo2 p = γ) ∧
    (∀ (p : ThreeStateParams) (γ : ℝ),
      p.PosInVivo → 0 ≤ γ →
      let p' : ThreeStateParams := { p with S_tot := S_expected_vivo3 p γ }
      0 ≤ S_expected_vivo3 p γ ∧
      ISIss_vivo3 p' = (1 + γ) * Iss_vivo3 p ∧
      (ISIss_vivo3 p' - Iss_vivo3 p) / Iss_vivo3 p = γ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (3a) In-vitro 2-state inversion
    intro p γ hp hγ hγ_lt
    rcases hp with ⟨h1, h2, h3, h4, hP, _⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hkap : 0 < p.kappa1 := by unfold TwoStateParams.kappa1; positivity
    have h1m : 0 < 1 - p.K_uf * γ := by linarith
    have hSnn : 0 ≤ S_expected_vitro2 p γ := by unfold S_expected_vitro2; positivity
    set p' : TwoStateParams := { p with S_tot := S_expected_vitro2 p γ }
    have hη_eq : p'.eta1 = p.kappa1 / (1 - p.K_uf * γ) - p.P_tot * (1 - p.K_uf * γ) := by
      change S_expected_vitro2 p γ - p.P_tot + p.kappa1 = _
      unfold S_expected_vitro2
      field_simp [ne_of_gt h1m]; ring
    have hdisc_sq : p'.eta1 ^ 2 + 4 * p'.kappa1 * p'.P_tot =
        (p.kappa1 / (1 - p.K_uf * γ) + p.P_tot * (1 - p.K_uf * γ)) ^ 2 := by
      have hprod : (p.kappa1 / (1 - p.K_uf * γ)) * (p.P_tot * (1 - p.K_uf * γ)) =
          p.kappa1 * p.P_tot := by field_simp [ne_of_gt h1m]
      change p'.eta1 ^ 2 + 4 * p.kappa1 * p.P_tot = _
      rw [hη_eq]; linear_combination -4 * hprod
    have hsum_pos : 0 ≤ p.kappa1 / (1 - p.K_uf * γ) + p.P_tot * (1 - p.K_uf * γ) := by positivity
    have hU' : Uss_vitro2 p' = p.P_tot * (1 - p.K_uf * γ) / (1 + p.K_uf) := by
      unfold Uss_vitro2
      rw [hdisc_sq, Real.sqrt_sq hsum_pos, hη_eq]
      change (p.kappa1 / (1 - p.K_uf * γ) + p.P_tot * (1 - p.K_uf * γ) -
        (p.kappa1 / (1 - p.K_uf * γ) - p.P_tot * (1 - p.K_uf * γ))) / (2 * (1 + p.K_uf)) = _
      field_simp [ne_of_gt (by linarith : 0 < 1 + p.K_uf)]; ring
    have hFSF' : FSFss_vitro2 p' = (1 + γ) * F0_vitro2 p := by
      have h1' : FSFss_vitro2 p' = p.P_tot - Uss_vitro2 p' := by
        unfold FSFss_vitro2 FSss_vitro2; dsimp [p']; ring
      rw [h1', hU']; unfold F0_vitro2
      field_simp [ne_of_gt (by linarith : 0 < 1 + p.K_uf),
        ne_of_gt (by linarith : 0 < p.K_uf + 1)]
      ring
    have hF0pos : 0 < F0_vitro2 p := by unfold F0_vitro2; positivity
    refine ⟨hSnn, hFSF', ?_, ?_, ?_⟩
    · rw [hFSF']; field_simp [ne_of_gt hF0pos]; ring
    · unfold S_expected_vitro2
      have hterm : 0 ≤ p.kappa1 * p.K_uf * γ / (1 - p.K_uf * γ) := by positivity
      linarith
    · intro hγ_pos
      unfold S_expected_vitro2
      field_simp [ne_of_gt hP, ne_of_gt hKuf, ne_of_gt hγ_pos, ne_of_gt h1m]
      ring
  · -- Strict monotonicity of S_expected_vitro2
    intro p γ₁ γ₂ hp hγ₁ hlt hγ₂_lt
    rcases hp with ⟨h1, h2, h3, h4, hP, _⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hkap : 0 < p.kappa1 := by unfold TwoStateParams.kappa1; positivity
    have hd1 : 0 < 1 - p.K_uf * γ₁ := by nlinarith
    have hd2 : 0 < 1 - p.K_uf * γ₂ := by linarith
    unfold S_expected_vitro2
    have hdiff : p.kappa1 * p.K_uf * γ₂ / (1 - p.K_uf * γ₂) -
        p.kappa1 * p.K_uf * γ₁ / (1 - p.K_uf * γ₁) =
        p.kappa1 * p.K_uf * (γ₂ - γ₁) / ((1 - p.K_uf * γ₂) * (1 - p.K_uf * γ₁)) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]; ring
    have hpos1 : 0 < p.kappa1 * p.K_uf * (γ₂ - γ₁) / ((1 - p.K_uf * γ₂) * (1 - p.K_uf * γ₁)) := by
      have : 0 < γ₂ - γ₁ := by linarith
      positivity
    have hpos2 : 0 < p.P_tot * p.K_uf * (γ₂ - γ₁) := by
      have : 0 < γ₂ - γ₁ := by linarith
      positivity
    linarith
  · -- (3b) In-vitro 3-state inversion
    intro p γ hp hγ hγ_lt
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, hP, _⟩
    have hKui : 0 < p.K_ui := div_pos h1 h2
    have hKif : 0 < p.K_if := div_pos h3 h4
    have hKis : 0 < p.K_is := div_pos h5 h6
    have hKt : 0 < p.K_uf_tilde := by unfold ThreeStateParams.K_uf_tilde; positivity
    have hkap : 0 < p.kappa2 := by unfold ThreeStateParams.kappa2; positivity
    have h1m : 0 < 1 - p.K_uf_tilde * γ := by linarith
    have hSnn : 0 ≤ S_expected_vitro3 p γ := by unfold S_expected_vitro3; positivity
    set p' : ThreeStateParams := { p with S_tot := S_expected_vitro3 p γ }
    have hη_eq : p'.eta2 = p.kappa2 / (1 - p.K_uf_tilde * γ) - p.P_tot * (1 - p.K_uf_tilde * γ) := by
      change S_expected_vitro3 p γ - p.P_tot + p.kappa2 = _
      unfold S_expected_vitro3
      field_simp [ne_of_gt h1m]; ring
    have hdisc_sq : p'.eta2 ^ 2 + 4 * p'.kappa2 * p'.P_tot =
        (p.kappa2 / (1 - p.K_uf_tilde * γ) + p.P_tot * (1 - p.K_uf_tilde * γ)) ^ 2 := by
      have hprod : (p.kappa2 / (1 - p.K_uf_tilde * γ)) * (p.P_tot * (1 - p.K_uf_tilde * γ)) =
          p.kappa2 * p.P_tot := by field_simp [ne_of_gt h1m]
      change p'.eta2 ^ 2 + 4 * p.kappa2 * p.P_tot = _
      rw [hη_eq]; linear_combination -4 * hprod
    have hsum_pos : 0 ≤ p.kappa2 / (1 - p.K_uf_tilde * γ) + p.P_tot * (1 - p.K_uf_tilde * γ) := by
      positivity
    have hD : 0 < 1 + p.K_ui + p.K_ui * p.K_if := by positivity
    have hD1 : 0 < 1 + p.K_ui * p.K_if := by positivity
    have hU' : Uss_vitro3 p' = p.P_tot * (1 - p.K_uf_tilde * γ) / (1 + p.K_ui + p.K_ui * p.K_if) := by
      unfold Uss_vitro3
      rw [hdisc_sq, Real.sqrt_sq hsum_pos, hη_eq]
      change (p.kappa2 / (1 - p.K_uf_tilde * γ) + p.P_tot * (1 - p.K_uf_tilde * γ) -
        (p.kappa2 / (1 - p.K_uf_tilde * γ) - p.P_tot * (1 - p.K_uf_tilde * γ))) /
        (2 * (1 + p.K_ui + p.K_ui * p.K_if)) = _
      field_simp [ne_of_gt hD]; ring
    have hISI' : ISIss_vitro3 p' = (1 + γ) * I0_vitro3 p := by
      have h1' : ISIss_vitro3 p' = p.P_tot - (1 + p.K_ui * p.K_if) * Uss_vitro3 p' := by
        unfold ISIss_vitro3 ISss_vitro3 Fss_vitro3
        change p.K_ui * Uss_vitro3 p' +
          (p.P_tot - Uss_vitro3 p' - p.K_ui * Uss_vitro3 p' - p.K_ui * p.K_if * Uss_vitro3 p') = _
        ring
      rw [h1', hU']; unfold I0_vitro3 ThreeStateParams.K_uf_tilde
      field_simp [ne_of_gt hD, ne_of_gt hD1]; ring
    have hI0pos : 0 < I0_vitro3 p := by unfold I0_vitro3; positivity
    refine ⟨hSnn, hISI', ?_⟩
    rw [hISI']; field_simp [ne_of_gt hI0pos]; ring
  · -- (3c) In-vivo 2-state linear inversion
    intro p γ hp hγ
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, _⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hKg : 0 < p.K_g := div_pos h5 h6
    have hden : 0 < 1 + p.K_fs * p.K_uf * p.K_g := by positivity
    have hFpos : 0 < Fss_vivo2 p := by unfold Fss_vivo2; positivity
    have hFSF' : FSFss_vivo2 { p with S_tot := S_expected_vivo2 p γ } = (1 + γ) * Fss_vivo2 p := by
      change p.K_uf * p.K_g +
          S_expected_vivo2 p γ * p.K_fs * p.K_uf * p.K_g / (1 + p.K_fs * p.K_uf * p.K_g) =
        (1 + γ) * (p.K_uf * p.K_g)
      unfold S_expected_vivo2
      field_simp [ne_of_gt hKfs, ne_of_gt hden]; ring
    refine ⟨by unfold S_expected_vivo2; positivity, hFSF', ?_⟩
    rw [hFSF']; field_simp [ne_of_gt hFpos]; ring
  · -- (3c) In-vivo 3-state linear inversion
    intro p γ hp hγ
    rcases hp with ⟨h1, h2, _, _, h5, h6, h7, h8, _⟩
    have hKui : 0 < p.K_ui := div_pos h1 h2
    have hKis : 0 < p.K_is := div_pos h5 h6
    have hKg : 0 < p.K_g := div_pos h7 h8
    have hden : 0 < 1 + p.K_is * p.K_ui * p.K_g := by positivity
    have hIpos : 0 < Iss_vivo3 p := by unfold Iss_vivo3; positivity
    have hISI' : ISIss_vivo3 { p with S_tot := S_expected_vivo3 p γ } = (1 + γ) * Iss_vivo3 p := by
      change p.K_ui * p.K_g +
          S_expected_vivo3 p γ * p.K_is * p.K_ui * p.K_g / (1 + p.K_is * p.K_ui * p.K_g) =
        (1 + γ) * (p.K_ui * p.K_g)
      unfold S_expected_vivo3
      field_simp [ne_of_gt hKis, ne_of_gt hden]; ring
    refine ⟨by unfold S_expected_vivo3; positivity, hISI', ?_⟩
    rw [hISI']; field_simp [ne_of_gt hIpos]; ring

/-! ### Suite 4: Pontryagin Adjoint Systems, Cooperative Metzler Single-Switch Bang-Bang & Erratum 5a -/

/-- **Suite 4 (`solution_pmp_hamiltonian_and_single_switch_bangbang`)**:
    1. Exact Pontryagin adjoint partial derivatives `-\partial H / \partial X` reproducing all 4
       adjoint ODE systems of Appendix C2 (in-vitro/in-vivo × two-state/three-state).
    2. **Verbatim Erratum 5a (Sec. 2.3 Eq. L359)**: over the half-open control constraint
       `0 <= u < u_max`, whenever `p_key > 1` no maximizer of `(p_key - 1) * a` exists in
       `[0, u_max)` (every admissible `u` is strictly beaten by `(u + u_max)/2`), whereas over the
       compact box `[0, u_max]` (Appendix C2 L1067), `bangBangControl u_max p_key` is the unique
       maximizer whenever `p_key != 1`.
    3. **Rigorous Cooperative/Metzler Single-Switch Bang-Bang Theorem (In-Vitro Two-State,
       completing Appendix C3)**:
       - Appendix C3 matrix `A` has strictly positive trace, strictly positive determinant, and
         nonnegative discriminant (two strictly positive real eigenvalues).
       - Full calculus proof (`HasDerivAt`) that ANY `C^1` solution of the backward Metzler ODE
         on `[0, T]` with `v_1(0) = w_Tol > 0`, `v_2(0) = 0`, bounded nonnegative `S, F` satisfies
         `v_1(tau) >= w_Tol * exp(-(k_uf^+ + k_uf^-) tau) > 0` on `[0, T]` and `v_2(tau) > 0` on
         `(0, T]`, hence `p_3'(t) < 0` wherever `F > 0` and at most one switch `p_3 = 1`.
    4. **Extension to In-Vivo Two-State (New 3x3 Metzler Theorem)**:
       Full calculus proof that ANY `C^1` solution of the 3x3 backward Metzler adjoint ODE
       `(v_1, v_2, v_3) = (p_2 + p_3 - p_1, -(p_2 + p_4), p_1)` satisfies `v_1 > 0` on `[0, T]` and
       `v_2 > 0, v_3 > 0` on `(0, T]`, proving single-switch Bang-Bang optimality in vivo too. -/
theorem solution_pmp_hamiltonian_and_single_switch_bangbang :
    -- (4a) Exact Hamiltonian derivatives across all 4 models (Appendix C2)
    (∀ (p : TwoStateParams) (U F S p1 p2 p3 u : ℝ),
      HasDerivAt (fun x => -H_vitro2 p x F S p1 p2 p3 u)
        (p.k_uf_p * p1 - (p.k_uf_p - p.k_fs_m) * p2 + p.k_fs_m * p3) U ∧
      HasDerivAt (fun x => -H_vitro2 p U x S p1 p2 p3 u)
        (-p.k_uf_m * p1 + (p.k_uf_m + p.k_fs_m + p.k_fs_p * S) * p2 +
          (p.k_fs_m + p.k_fs_p * S) * p3) F ∧
      HasDerivAt (fun x => -H_vitro2 p U F x p1 p2 p3 u)
        (p.k_fs_p * F * p2 + p.k_fs_p * F * p3) S) ∧
    (∀ (p : ThreeStateParams) (U I ISI S p1 p2 p3 p4 u : ℝ),
      HasDerivAt (fun x => -H_vitro3 p x I ISI S p1 p2 p3 p4 u)
        (p.k_ui_p * p1 - (p.k_ui_p - p.k_if_m) * (p2 + p3)) U ∧
      HasDerivAt (fun x => -H_vitro3 p U x ISI S p1 p2 p3 p4 u)
        (-p.k_ui_m * p1 + (p.k_ui_m + p.k_if_p) * (p2 + p3) +
          (p.k_is_m + p.k_is_p * S) * (p2 + p4)) I ∧
      HasDerivAt (fun x => -H_vitro3 p U I x S p1 p2 p3 p4 u)
        (p.k_if_m * (p2 + p3) - p.k_is_m * (p2 + p4)) ISI ∧
      HasDerivAt (fun x => -H_vitro3 p U I ISI x p1 p2 p3 p4 u)
        (p.k_is_p * I * (p2 + p4)) S) ∧
    (∀ (p : TwoStateParams) (U F FSF S p1 p2 p3 p4 u : ℝ),
      HasDerivAt (fun x => -H_vivo2 p x F FSF S p1 p2 p3 p4 u)
        ((p.k_uf_p + p.k_g_m) * p1 - p.k_uf_p * (p2 + p3)) U ∧
      HasDerivAt (fun x => -H_vivo2 p U x FSF S p1 p2 p3 p4 u)
        (-p.k_uf_m * (p1 - p2 - p3) + (p.k_fs_m + p.k_fs_p * S) * (p2 + p4)) F ∧
      HasDerivAt (fun x => -H_vivo2 p U F x S p1 p2 p3 p4 u)
        (-p.k_fs_m * (p2 + p4)) FSF ∧
      HasDerivAt (fun x => -H_vivo2 p U F FSF x p1 p2 p3 p4 u)
        (p.k_fs_p * F * (p2 + p4)) S) ∧
    (∀ (p : ThreeStateParams) (U I F ISI S p1 p2 p3 p4 p5 u : ℝ),
      HasDerivAt (fun x => -H_vivo3 p x I F ISI S p1 p2 p3 p4 p5 u)
        (p.k_ui_p * (p1 - p2 - p4) + p.k_g_m * p1) U ∧
      HasDerivAt (fun x => -H_vivo3 p U x F ISI S p1 p2 p3 p4 p5 u)
        (-p.k_ui_m * (p1 - p2 - p4) + p.k_if_p * (p2 - p3 + p4) +
          (p.k_is_m + p.k_is_p * S) * (p2 + p5)) I ∧
      HasDerivAt (fun x => -H_vivo3 p U I x ISI S p1 p2 p3 p4 p5 u)
        (-p.k_if_m * (p2 - p3 + p4)) F ∧
      HasDerivAt (fun x => -H_vivo3 p U I F x S p1 p2 p3 p4 p5 u)
        (-p.k_is_m * (p2 + p5)) ISI ∧
      HasDerivAt (fun x => -H_vivo3 p U I F ISI x p1 p2 p3 p4 p5 u)
        (p.k_is_p * I * (p2 + p5)) S) ∧
    -- (4b) VERBATIM ERRATUM 5a (open bound u < u_max) + compact Bang-Bang maximizer
    (∀ (u_max p_key : ℝ), 0 < u_max →
      (1 < p_key → ∀ u, 0 ≤ u → u < u_max →
        ∃ a, 0 ≤ a ∧ a < u_max ∧ (p_key - 1) * u < (p_key - 1) * a) ∧
      (0 ≤ bangBangControl u_max p_key ∧ bangBangControl u_max p_key ≤ u_max) ∧
      (∀ a, 0 ≤ a → a ≤ u_max →
        (p_key - 1) * a ≤ (p_key - 1) * bangBangControl u_max p_key) ∧
      (p_key ≠ 1 → ∀ a, 0 ≤ a → a ≤ u_max → a ≠ bangBangControl u_max p_key →
        (p_key - 1) * a < (p_key - 1) * bangBangControl u_max p_key)) ∧
    -- (4c) Appendix C3 positive-eigenvalue spectrum + FULL RIGOROUS 2x2 Metzler single-switch proof
    (∀ (p : TwoStateParams) (F S : ℝ), p.PosInVitro → 0 ≤ F → 0 ≤ S →
      0 < Matrix.trace (matrixA_C3 p F S) ∧
      0 < Matrix.det (matrixA_C3 p F S) ∧
      0 ≤ (Matrix.trace (matrixA_C3 p F S)) ^ 2 - 4 * Matrix.det (matrixA_C3 p F S)) ∧
    (∀ (p : TwoStateParams) (T w_Tol M : ℝ) (v₁ v₂ S F : ℝ → ℝ),
      p.PosInVitro → 0 < T → 0 < w_Tol → 0 < M →
      v₁ 0 = w_Tol → v₂ 0 = 0 →
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ S τ ∧ 0 ≤ F τ ∧
        p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ ≤ M) →
      (∀ τ ∈ Set.Icc 0 T,
        HasDerivAt v₁ (-(p.k_uf_p + p.k_uf_m) * v₁ τ + p.k_fs_p * S τ * v₂ τ) τ ∧
        HasDerivAt v₂ (p.k_uf_m * v₁ τ -
          (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ) * v₂ τ) τ) →
      (∀ τ ∈ Set.Icc 0 T, w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ ∧ 0 < v₁ τ) ∧
      (∀ τ ∈ Set.Ioc 0 T, 0 < v₂ τ)) ∧
    -- (4d) Strict single-switch consequence for key adjoint p_3 (with p_3(T) = 0)
    (∀ (T : ℝ) (p₃ : ℝ → ℝ), 0 < T →
      StrictAntiOn p₃ (Set.Icc 0 T) → p₃ T = 0 →
      (p₃ 0 ≤ 1 → ∀ t ∈ Set.Ioc 0 T, p₃ t < 1) ∧
      (∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T, p₃ t₁ = 1 → p₃ t₂ = 1 → t₁ = t₂) ∧
      (∀ t_sw ∈ Set.Icc 0 T, p₃ t_sw = 1 →
        t_sw < T ∧
        (∀ t ∈ Set.Ico 0 t_sw, 1 < p₃ t) ∧
        (∀ t ∈ Set.Ioc t_sw T, p₃ t < 1))) ∧
    -- (4e) NEW 3x3 Metzler cooperative positivity theorem for the IN-VIVO TWO-STATE model
    (∀ (p : TwoStateParams) (T w_Tol M : ℝ) (v₁ v₂ v₃ S F : ℝ → ℝ),
      p.PosInVivo → 0 < T → 0 < w_Tol → 0 < M →
      v₁ 0 = w_Tol → v₂ 0 = 0 → v₃ 0 = 0 →
      (∀ τ ∈ Set.Icc 0 T, 0 ≤ S τ ∧ 0 ≤ F τ ∧
        p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ ≤ M) →
      (∀ τ ∈ Set.Icc 0 T,
        HasDerivAt v₁ (-(p.k_uf_p + p.k_uf_m) * v₁ τ + p.k_fs_p * S τ * v₂ τ +
          p.k_g_m * v₃ τ) τ ∧
        HasDerivAt v₂ (p.k_uf_m * v₁ τ -
          (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ) * v₂ τ) τ ∧
        HasDerivAt v₃ (p.k_uf_p * v₁ τ - p.k_g_m * v₃ τ) τ) →
      (∀ τ ∈ Set.Icc 0 T, w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ ∧ 0 < v₁ τ) ∧
      (∀ τ ∈ Set.Ioc 0 T, 0 < v₂ τ ∧ 0 < v₃ τ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (4a) In-vitro 2-state Hamiltonian derivatives
    intro p U F S p1 p2 p3 u
    refine ⟨?_, ?_, ?_⟩
    · have hlin : (fun x => -H_vitro2 p x F S p1 p2 p3 u) =
          fun x => (p.k_uf_p * p1 - (p.k_uf_p - p.k_fs_m) * p2 + p.k_fs_m * p3) * x +
            (-H_vitro2 p 0 F S p1 p2 p3 u) := by ext x; unfold H_vitro2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ U
    · have hlin : (fun x => -H_vitro2 p U x S p1 p2 p3 u) =
          fun x => (-p.k_uf_m * p1 + (p.k_uf_m + p.k_fs_m + p.k_fs_p * S) * p2 +
            (p.k_fs_m + p.k_fs_p * S) * p3) * x + (-H_vitro2 p U 0 S p1 p2 p3 u) := by
        ext x; unfold H_vitro2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ F
    · have hlin : (fun x => -H_vitro2 p U F x p1 p2 p3 u) =
          fun x => (p.k_fs_p * F * p2 + p.k_fs_p * F * p3) * x +
            (-H_vitro2 p U F 0 p1 p2 p3 u) := by ext x; unfold H_vitro2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ S
  · -- (4a) In-vitro 3-state Hamiltonian derivatives
    intro p U I ISI S p1 p2 p3 p4 u
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlin : (fun x => -H_vitro3 p x I ISI S p1 p2 p3 p4 u) =
          fun x => (p.k_ui_p * p1 - (p.k_ui_p - p.k_if_m) * (p2 + p3)) * x +
            (-H_vitro3 p 0 I ISI S p1 p2 p3 p4 u) := by ext x; unfold H_vitro3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ U
    · have hlin : (fun x => -H_vitro3 p U x ISI S p1 p2 p3 p4 u) =
          fun x => (-p.k_ui_m * p1 + (p.k_ui_m + p.k_if_p) * (p2 + p3) +
            (p.k_is_m + p.k_is_p * S) * (p2 + p4)) * x +
            (-H_vitro3 p U 0 ISI S p1 p2 p3 p4 u) := by ext x; unfold H_vitro3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ I
    · have hlin : (fun x => -H_vitro3 p U I x S p1 p2 p3 p4 u) =
          fun x => (p.k_if_m * (p2 + p3) - p.k_is_m * (p2 + p4)) * x +
            (-H_vitro3 p U I 0 S p1 p2 p3 p4 u) := by ext x; unfold H_vitro3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ ISI
    · have hlin : (fun x => -H_vitro3 p U I ISI x p1 p2 p3 p4 u) =
          fun x => (p.k_is_p * I * (p2 + p4)) * x +
            (-H_vitro3 p U I ISI 0 p1 p2 p3 p4 u) := by ext x; unfold H_vitro3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ S
  · -- (4a) In-vivo 2-state Hamiltonian derivatives
    intro p U F FSF S p1 p2 p3 p4 u
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlin : (fun x => -H_vivo2 p x F FSF S p1 p2 p3 p4 u) =
          fun x => ((p.k_uf_p + p.k_g_m) * p1 - p.k_uf_p * (p2 + p3)) * x +
            (-H_vivo2 p 0 F FSF S p1 p2 p3 p4 u) := by ext x; unfold H_vivo2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ U
    · have hlin : (fun x => -H_vivo2 p U x FSF S p1 p2 p3 p4 u) =
          fun x => (-p.k_uf_m * (p1 - p2 - p3) + (p.k_fs_m + p.k_fs_p * S) * (p2 + p4)) * x +
            (-H_vivo2 p U 0 FSF S p1 p2 p3 p4 u) := by ext x; unfold H_vivo2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ F
    · have hlin : (fun x => -H_vivo2 p U F x S p1 p2 p3 p4 u) =
          fun x => (-p.k_fs_m * (p2 + p4)) * x + (-H_vivo2 p U F 0 S p1 p2 p3 p4 u) := by
        ext x; unfold H_vivo2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ FSF
    · have hlin : (fun x => -H_vivo2 p U F FSF x p1 p2 p3 p4 u) =
          fun x => (p.k_fs_p * F * (p2 + p4)) * x + (-H_vivo2 p U F FSF 0 p1 p2 p3 p4 u) := by
        ext x; unfold H_vivo2; ring
      rw [hlin]; exact hasDerivAt_linear _ _ S
  · -- (4a) In-vivo 3-state Hamiltonian derivatives
    intro p U I F ISI S p1 p2 p3 p4 p5 u
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hlin : (fun x => -H_vivo3 p x I F ISI S p1 p2 p3 p4 p5 u) =
          fun x => (p.k_ui_p * (p1 - p2 - p4) + p.k_g_m * p1) * x +
            (-H_vivo3 p 0 I F ISI S p1 p2 p3 p4 p5 u) := by ext x; unfold H_vivo3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ U
    · have hlin : (fun x => -H_vivo3 p U x F ISI S p1 p2 p3 p4 p5 u) =
          fun x => (-p.k_ui_m * (p1 - p2 - p4) + p.k_if_p * (p2 - p3 + p4) +
            (p.k_is_m + p.k_is_p * S) * (p2 + p5)) * x +
            (-H_vivo3 p U 0 F ISI S p1 p2 p3 p4 p5 u) := by ext x; unfold H_vivo3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ I
    · have hlin : (fun x => -H_vivo3 p U I x ISI S p1 p2 p3 p4 p5 u) =
          fun x => (-p.k_if_m * (p2 - p3 + p4)) * x +
            (-H_vivo3 p U I 0 ISI S p1 p2 p3 p4 p5 u) := by ext x; unfold H_vivo3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ F
    · have hlin : (fun x => -H_vivo3 p U I F x S p1 p2 p3 p4 p5 u) =
          fun x => (-p.k_is_m * (p2 + p5)) * x +
            (-H_vivo3 p U I F 0 S p1 p2 p3 p4 p5 u) := by ext x; unfold H_vivo3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ ISI
    · have hlin : (fun x => -H_vivo3 p U I F ISI x p1 p2 p3 p4 p5 u) =
          fun x => (p.k_is_p * I * (p2 + p5)) * x +
            (-H_vivo3 p U I F ISI 0 p1 p2 p3 p4 p5 u) := by ext x; unfold H_vivo3; ring
      rw [hlin]; exact hasDerivAt_linear _ _ S
  · -- (4b) Erratum 5a + Bang-Bang maximizer
    intro u_max p_key humax
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hp u hu0 hult
      refine ⟨(u + u_max) / 2, by linarith, by linarith, by nlinarith⟩
    · unfold bangBangControl; split_ifs <;> exact ⟨by linarith, by linarith⟩
    · intro a ha0 ha1
      unfold bangBangControl
      split_ifs with h
      · nlinarith
      · push Not at h; nlinarith
    · intro hne a ha0 ha1 hane
      unfold bangBangControl at hane ⊢
      by_cases h : 1 < p_key
      · rw [if_pos h] at hane ⊢
        have halt : a < u_max := lt_of_le_of_ne ha1 hane
        nlinarith
      · rw [if_neg h] at hane ⊢
        have hlt : p_key < 1 := lt_of_le_of_ne (not_lt.mp h) hne
        have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hane)
        nlinarith
  · -- (4c) Appendix C3 matrix A spectrum
    intro p F S hp hF hS
    rcases hp with ⟨h1, h2, h3, h4, _, _⟩
    have htr : Matrix.trace (matrixA_C3 p F S) =
        p.k_uf_p + p.k_uf_m + p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F := by
      simp [matrixA_C3, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
    have hdet : Matrix.det (matrixA_C3 p F S) =
        p.k_uf_p * (p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F) +
        p.k_uf_m * (p.k_fs_m + p.k_fs_p * F) := by
      rw [Matrix.det_fin_two]; simp [matrixA_C3]; ring
    have hdisc : (Matrix.trace (matrixA_C3 p F S)) ^ 2 - 4 * Matrix.det (matrixA_C3 p F S) =
        ((p.k_uf_p + p.k_uf_m) - (p.k_fs_m + p.k_fs_p * S + p.k_fs_p * F)) ^ 2 +
        4 * p.k_uf_m * p.k_fs_p * S := by
      rw [htr, hdet]; ring
    exact ⟨by rw [htr]; positivity, by rw [hdet]; positivity, by rw [hdisc]; positivity⟩
  · -- (4c) Rigorous 2x2 Metzler positivity proof (in-vitro two-state)
    intro p T w_Tol M v₁ v₂ S F hp hT hw hM hv10 hv20 hSF hode
    rcases hp with ⟨h1, h2, h3, h4, _, _⟩
    have hc1 : ContinuousOn v₁ (Set.Icc 0 T) := fun τ hτ =>
      (hode τ hτ).1.continuousAt.continuousWithinAt
    have hc2 : ContinuousOn v₂ (Set.Icc 0 T) := fun τ hτ =>
      (hode τ hτ).2.continuousAt.continuousWithinAt
    have hnn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ v₁ τ ∧ 0 ≤ v₂ τ := by
      set L := M + p.k_uf_m + 1
      have hpos_eps : ∀ ε > 0, ∀ τ ∈ Set.Icc 0 T,
          0 < v₁ τ + ε * Real.exp (L * τ) ∧ 0 < v₂ τ + ε * Real.exp (L * τ) := by
        intro ε hε
        let w₁ := fun τ => v₁ τ + ε * Real.exp (L * τ)
        let w₂ := fun τ => v₂ τ + ε * Real.exp (L * τ)
        by_contra hnot
        push Not at hnot
        have hex : ∃ τ ∈ Set.Icc 0 T, w₁ τ ≤ 0 ∨ w₂ τ ≤ 0 := by
          rcases hnot with ⟨τ, hτ, hfail⟩
          by_cases h1le : w₁ τ ≤ 0
          · exact ⟨τ, hτ, Or.inl h1le⟩
          · push Not at h1le
            exact ⟨τ, hτ, Or.inr (hfail h1le)⟩
        have hcexp : ContinuousOn (fun τ => ε * Real.exp (L * τ)) (Set.Icc 0 T) :=
          ((continuous_const.mul continuous_id).rexp.const_mul ε).continuousOn
        rcases exists_first_zero_pair (hc1.add hcexp) (hc2.add hcexp)
            (by dsimp [w₁]; rw [hv10]; simp; linarith)
            (by dsimp [w₂]; rw [hv20]; simp; linarith) hex with
          ⟨τ₀, hτ₀_Ioc, hbefore, hnn1, hnn2, hzero⟩
        have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := ⟨le_of_lt hτ₀_Ioc.1, hτ₀_Ioc.2⟩
        have hdexp : HasDerivAt (fun τ => ε * Real.exp (L * τ))
            (ε * L * Real.exp (L * τ₀)) τ₀ :=
          ((hasDerivAt_exp_mul L τ₀).const_mul ε).congr_deriv (by ring)
        have hepos : 0 < ε * Real.exp (L * τ₀) := mul_pos hε (Real.exp_pos _)
        have hSF0 := hSF τ₀ hτ₀_Icc
        rcases hzero with hz1 | hz2
        · have hv1_eq : v₁ τ₀ = -(ε * Real.exp (L * τ₀)) := by dsimp [w₁] at hz1; linarith
          have hv2_ge : -(ε * Real.exp (L * τ₀)) ≤ v₂ τ₀ := by dsimp [w₂] at hnn2; linarith
          have hdpos : 0 < -(p.k_uf_p + p.k_uf_m) * v₁ τ₀ + p.k_fs_p * S τ₀ * v₂ τ₀ +
              ε * L * Real.exp (L * τ₀) := by
            have hkS_le : p.k_fs_p * S τ₀ ≤ M := by nlinarith [hSF0.2.1, hSF0.2.2]
            have h1' : p.k_fs_p * S τ₀ * (-(ε * Real.exp (L * τ₀))) ≤
                p.k_fs_p * S τ₀ * v₂ τ₀ :=
              mul_le_mul_of_nonneg_left hv2_ge (by nlinarith [hSF0.1])
            have h2' : -(p.k_uf_p + p.k_uf_m) * v₁ τ₀ =
                (p.k_uf_p + p.k_uf_m) * (ε * Real.exp (L * τ₀)) := by rw [hv1_eq]; ring
            have h3' : 0 < (p.k_uf_p + p.k_uf_m + L - p.k_fs_p * S τ₀) *
                (ε * Real.exp (L * τ₀)) :=
              mul_pos (by dsimp [L]; linarith) hepos
            linarith
          exact not_hasDerivAt_pos_of_first_zero hτ₀_Ioc.1 hdpos ((hode τ₀ hτ₀_Icc).1.add hdexp)
            hz1 (fun τ h0 hlt => (hbefore τ h0 hlt).1)
        · have hv2_eq : v₂ τ₀ = -(ε * Real.exp (L * τ₀)) := by dsimp [w₂] at hz2; linarith
          have hv1_ge : -(ε * Real.exp (L * τ₀)) ≤ v₁ τ₀ := by dsimp [w₁] at hnn1; linarith
          have hdpos : 0 < p.k_uf_m * v₁ τ₀ -
              (p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀) * v₂ τ₀ +
              ε * L * Real.exp (L * τ₀) := by
            have h1' : p.k_uf_m * (-(ε * Real.exp (L * τ₀))) ≤ p.k_uf_m * v₁ τ₀ :=
              mul_le_mul_of_nonneg_left hv1_ge (le_of_lt h2)
            have h2' : 0 ≤ -(p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀) * v₂ τ₀ := by
              rw [hv2_eq]
              have hcoeff_nn : 0 ≤ p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀ := by
                have := hSF0.1; have := hSF0.2.1; positivity
              nlinarith
            have h3' : 0 < (L - p.k_uf_m) * (ε * Real.exp (L * τ₀)) :=
              mul_pos (by dsimp [L]; linarith) hepos
            linarith
          exact not_hasDerivAt_pos_of_first_zero hτ₀_Ioc.1 hdpos ((hode τ₀ hτ₀_Icc).2.add hdexp)
            hz2 (fun τ h0 hlt => (hbefore τ h0 hlt).2)
      have hge0 : ∀ (v : ℝ → ℝ) (τ : ℝ), (∀ ε > 0, 0 < v τ + ε * Real.exp (L * τ)) → 0 ≤ v τ := by
        intro v τ h
        by_contra hlt; push Not at hlt
        set ε := (-v τ) / (2 * Real.exp (L * τ))
        have hε : 0 < ε := div_pos (by linarith) (by positivity)
        have h1' := h ε hε
        have hcalc : ε * Real.exp (L * τ) = -v τ / 2 := by
          dsimp [ε]; field_simp [ne_of_gt (Real.exp_pos (L * τ))]
        linarith
      intro τ hτ
      exact ⟨hge0 v₁ τ (fun ε hε => (hpos_eps ε hε τ hτ).1),
             hge0 v₂ τ (fun ε hε => (hpos_eps ε hε τ hτ).2)⟩
    have hv1_lb : ∀ τ ∈ Set.Icc 0 T,
        w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ ∧ 0 < v₁ τ := by
      let g₁ := fun τ => Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ
      have hdg₁ : ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt g₁ (Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * (p.k_fs_p * S τ * v₂ τ)) τ := by
        intro τ hτ
        exact ((hasDerivAt_exp_mul (p.k_uf_p + p.k_uf_m) τ).mul (hode τ hτ).1).congr_deriv (by ring)
      have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 T) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
          (f' := fun τ => Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * (p.k_fs_p * S τ * v₂ τ)) ?_ ?_ ?_
        · exact fun τ hτ => (hdg₁ τ hτ).continuousAt.continuousWithinAt
        · intro τ hτ; exact (hdg₁ τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
          have := (hSF τ hτ').1
          have := (hnn τ hτ').2
          positivity
      intro τ hτ
      have hle : g₁ 0 ≤ g₁ τ := hg₁_mono ⟨le_refl 0, le_of_lt hT⟩ hτ hτ.1
      dsimp [g₁] at hle
      rw [hv10, mul_zero, Real.exp_zero, one_mul] at hle
      have hmul : w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ := by
        have h2' := mul_le_mul_of_nonneg_right hle
          (le_of_lt (Real.exp_pos (-(p.k_uf_p + p.k_uf_m) * τ)))
        have hexp_inv : Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
            Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) = 1 := by
          have hz : (p.k_uf_p + p.k_uf_m) * τ + -(p.k_uf_p + p.k_uf_m) * τ = 0 := by ring
          rw [← Real.exp_add, hz, Real.exp_zero]
        have h3' : Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ *
            Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) = v₁ τ := by
          calc
            Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ *
                Real.exp (-(p.k_uf_p + p.k_uf_m) * τ)
                = (Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
                    Real.exp (-(p.k_uf_p + p.k_uf_m) * τ)) * v₁ τ := by ring
            _ = 1 * v₁ τ := by rw [hexp_inv]
            _ = v₁ τ := one_mul _
        linarith
      exact ⟨hmul, lt_of_lt_of_le (mul_pos hw (Real.exp_pos _)) hmul⟩
    have hv2_pos : ∀ τ ∈ Set.Ioc 0 T, 0 < v₂ τ := by
      let g₂ := fun τ => Real.exp (M * τ) * v₂ τ
      have hdg₂ : ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt g₂ (Real.exp (M * τ) * (p.k_uf_m * v₁ τ +
            (M - (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ)) * v₂ τ)) τ := by
        intro τ hτ
        exact ((hasDerivAt_exp_mul M τ).mul (hode τ hτ).2).congr_deriv (by ring)
      have hg₂_smono : StrictMonoOn g₂ (Set.Icc 0 T) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
          (f' := fun τ => Real.exp (M * τ) * (p.k_uf_m * v₁ τ +
            (M - (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ)) * v₂ τ)) ?_ ?_ ?_
        · exact fun τ hτ => (hdg₂ τ hτ).continuousAt.continuousWithinAt
        · intro τ hτ; exact (hdg₂ τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
          have h1' := (hv1_lb τ hτ').2
          have h2' := (hnn τ hτ').2
          have h3' := (hSF τ hτ').2.2
          exact mul_pos (Real.exp_pos _) (by nlinarith)
      intro τ hτ
      have hlt : g₂ 0 < g₂ τ :=
        hg₂_smono ⟨le_refl 0, le_of_lt hT⟩ ⟨le_of_lt hτ.1, hτ.2⟩ hτ.1
      have hg0 : g₂ 0 = 0 := by dsimp [g₂]; rw [hv20]; simp
      rw [hg0] at hlt
      exact pos_of_mul_pos_right hlt (le_of_lt (Real.exp_pos _))
    exact ⟨hv1_lb, hv2_pos⟩
  · -- (4d) Strict single-switch consequence
    intro T p₃ hT hanti hpT
    refine ⟨?_, ?_, ?_⟩
    · intro hp0 t ht
      have hlt : p₃ t < p₃ 0 := hanti ⟨le_refl 0, le_of_lt hT⟩ ⟨le_of_lt ht.1, ht.2⟩ ht.1
      linarith
    · intro t₁ ht₁ t₂ ht₂ h1 h2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · linarith [hanti ht₁ ht₂ hlt]
      · linarith [hanti ht₂ ht₁ hgt]
    · intro t_sw htsw h1
      have hltT : t_sw < T := by
        rcases eq_or_lt_of_le htsw.2 with hEq | hlt
        · rw [hEq, hpT] at h1; linarith
        · exact hlt
      refine ⟨hltT, ?_, ?_⟩
      · intro t ht
        have hgt : p₃ t_sw < p₃ t :=
          hanti ⟨ht.1, le_trans (le_of_lt ht.2) htsw.2⟩ htsw ht.2
        linarith
      · intro t ht
        have hlt : p₃ t < p₃ t_sw :=
          hanti htsw ⟨le_trans htsw.1 (le_of_lt ht.1), ht.2⟩ ht.1
        linarith
  · -- (4e) NEW 3x3 Metzler cooperative positivity theorem (in-vivo two-state)
    intro p T w_Tol M v₁ v₂ v₃ S F hp hT hw hM hv10 hv20 hv30 hSF hode
    rcases hp with ⟨h1, h2, h3, h4, _, h6, _⟩
    have hc1 : ContinuousOn v₁ (Set.Icc 0 T) := fun τ hτ =>
      (hode τ hτ).1.continuousAt.continuousWithinAt
    have hc2 : ContinuousOn v₂ (Set.Icc 0 T) := fun τ hτ =>
      (hode τ hτ).2.1.continuousAt.continuousWithinAt
    have hc3 : ContinuousOn v₃ (Set.Icc 0 T) := fun τ hτ =>
      (hode τ hτ).2.2.continuousAt.continuousWithinAt
    have hnn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ v₁ τ ∧ 0 ≤ v₂ τ ∧ 0 ≤ v₃ τ := by
      set L := M + p.k_uf_p + p.k_uf_m + p.k_g_m + 1
      have hpos_eps : ∀ ε > 0, ∀ τ ∈ Set.Icc 0 T,
          0 < v₁ τ + ε * Real.exp (L * τ) ∧
          0 < v₂ τ + ε * Real.exp (L * τ) ∧
          0 < v₃ τ + ε * Real.exp (L * τ) := by
        intro ε hε
        let w₁ := fun τ => v₁ τ + ε * Real.exp (L * τ)
        let w₂ := fun τ => v₂ τ + ε * Real.exp (L * τ)
        let w₃ := fun τ => v₃ τ + ε * Real.exp (L * τ)
        by_contra hnot
        push Not at hnot
        have hex : ∃ τ ∈ Set.Icc 0 T, w₁ τ ≤ 0 ∨ w₂ τ ≤ 0 ∨ w₃ τ ≤ 0 := by
          rcases hnot with ⟨τ, hτ, hfail⟩
          by_cases h1le : w₁ τ ≤ 0
          · exact ⟨τ, hτ, Or.inl h1le⟩
          · push Not at h1le
            by_cases h2le : w₂ τ ≤ 0
            · exact ⟨τ, hτ, Or.inr (Or.inl h2le)⟩
            · push Not at h2le
              exact ⟨τ, hτ, Or.inr (Or.inr (hfail h1le h2le))⟩
        have hcexp : ContinuousOn (fun τ => ε * Real.exp (L * τ)) (Set.Icc 0 T) :=
          ((continuous_const.mul continuous_id).rexp.const_mul ε).continuousOn
        rcases exists_first_zero_triple (hc1.add hcexp) (hc2.add hcexp) (hc3.add hcexp)
            (by dsimp [w₁]; rw [hv10]; simp; linarith)
            (by dsimp [w₂]; rw [hv20]; simp; linarith)
            (by dsimp [w₃]; rw [hv30]; simp; linarith) hex with
          ⟨τ₀, hτ₀_Ioc, hbefore, hnn1, hnn2, hnn3, hzero⟩
        have hτ₀_Icc : τ₀ ∈ Set.Icc 0 T := ⟨le_of_lt hτ₀_Ioc.1, hτ₀_Ioc.2⟩
        have hdexp : HasDerivAt (fun τ => ε * Real.exp (L * τ))
            (ε * L * Real.exp (L * τ₀)) τ₀ :=
          ((hasDerivAt_exp_mul L τ₀).const_mul ε).congr_deriv (by ring)
        have hepos : 0 < ε * Real.exp (L * τ₀) := mul_pos hε (Real.exp_pos _)
        have hSF0 := hSF τ₀ hτ₀_Icc
        rcases hzero with hz1 | hz2 | hz3
        · have hv1_eq : v₁ τ₀ = -(ε * Real.exp (L * τ₀)) := by dsimp [w₁] at hz1; linarith
          have hv2_ge : -(ε * Real.exp (L * τ₀)) ≤ v₂ τ₀ := by dsimp [w₂] at hnn2; linarith
          have hv3_ge : -(ε * Real.exp (L * τ₀)) ≤ v₃ τ₀ := by dsimp [w₃] at hnn3; linarith
          have hdpos : 0 < -(p.k_uf_p + p.k_uf_m) * v₁ τ₀ + p.k_fs_p * S τ₀ * v₂ τ₀ +
              p.k_g_m * v₃ τ₀ + ε * L * Real.exp (L * τ₀) := by
            have hkS_le : p.k_fs_p * S τ₀ ≤ M := by nlinarith [hSF0.2.1, hSF0.2.2]
            have h1' : p.k_fs_p * S τ₀ * (-(ε * Real.exp (L * τ₀))) ≤
                p.k_fs_p * S τ₀ * v₂ τ₀ :=
              mul_le_mul_of_nonneg_left hv2_ge (by nlinarith [hSF0.1])
            have h2' : p.k_g_m * (-(ε * Real.exp (L * τ₀))) ≤ p.k_g_m * v₃ τ₀ :=
              mul_le_mul_of_nonneg_left hv3_ge (le_of_lt h6)
            have h3' : -(p.k_uf_p + p.k_uf_m) * v₁ τ₀ =
                (p.k_uf_p + p.k_uf_m) * (ε * Real.exp (L * τ₀)) := by rw [hv1_eq]; ring
            have h4' : 0 < (p.k_uf_p + p.k_uf_m + L - p.k_fs_p * S τ₀ - p.k_g_m) *
                (ε * Real.exp (L * τ₀)) :=
              mul_pos (by dsimp [L]; linarith) hepos
            linarith
          exact not_hasDerivAt_pos_of_first_zero hτ₀_Ioc.1 hdpos ((hode τ₀ hτ₀_Icc).1.add hdexp)
            hz1 (fun τ h0 hlt => (hbefore τ h0 hlt).1)
        · have hv2_eq : v₂ τ₀ = -(ε * Real.exp (L * τ₀)) := by dsimp [w₂] at hz2; linarith
          have hv1_ge : -(ε * Real.exp (L * τ₀)) ≤ v₁ τ₀ := by dsimp [w₁] at hnn1; linarith
          have hdpos : 0 < p.k_uf_m * v₁ τ₀ -
              (p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀) * v₂ τ₀ +
              ε * L * Real.exp (L * τ₀) := by
            have h1' : p.k_uf_m * (-(ε * Real.exp (L * τ₀))) ≤ p.k_uf_m * v₁ τ₀ :=
              mul_le_mul_of_nonneg_left hv1_ge (le_of_lt h2)
            have h2' : 0 ≤ -(p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀) * v₂ τ₀ := by
              rw [hv2_eq]
              have hcoeff_nn : 0 ≤ p.k_fs_m + p.k_fs_p * S τ₀ + p.k_fs_p * F τ₀ := by
                have := hSF0.1; have := hSF0.2.1; positivity
              nlinarith
            have h3' : 0 < (L - p.k_uf_m) * (ε * Real.exp (L * τ₀)) :=
              mul_pos (by dsimp [L]; linarith) hepos
            linarith
          exact not_hasDerivAt_pos_of_first_zero hτ₀_Ioc.1 hdpos ((hode τ₀ hτ₀_Icc).2.1.add hdexp)
            hz2 (fun τ h0 hlt => (hbefore τ h0 hlt).2.1)
        · have hv3_eq : v₃ τ₀ = -(ε * Real.exp (L * τ₀)) := by dsimp [w₃] at hz3; linarith
          have hv1_ge : -(ε * Real.exp (L * τ₀)) ≤ v₁ τ₀ := by dsimp [w₁] at hnn1; linarith
          have hdpos : 0 < p.k_uf_p * v₁ τ₀ - p.k_g_m * v₃ τ₀ + ε * L * Real.exp (L * τ₀) := by
            have h1' : p.k_uf_p * (-(ε * Real.exp (L * τ₀))) ≤ p.k_uf_p * v₁ τ₀ :=
              mul_le_mul_of_nonneg_left hv1_ge (le_of_lt h1)
            have h2' : 0 ≤ -p.k_g_m * v₃ τ₀ := by rw [hv3_eq]; nlinarith
            have h3' : 0 < (L - p.k_uf_p) * (ε * Real.exp (L * τ₀)) :=
              mul_pos (by dsimp [L]; linarith) hepos
            linarith
          exact not_hasDerivAt_pos_of_first_zero hτ₀_Ioc.1 hdpos ((hode τ₀ hτ₀_Icc).2.2.add hdexp)
            hz3 (fun τ h0 hlt => (hbefore τ h0 hlt).2.2)
      have hge0 : ∀ (v : ℝ → ℝ) (τ : ℝ), (∀ ε > 0, 0 < v τ + ε * Real.exp (L * τ)) → 0 ≤ v τ := by
        intro v τ h
        by_contra hlt; push Not at hlt
        set ε := (-v τ) / (2 * Real.exp (L * τ))
        have hε : 0 < ε := div_pos (by linarith) (by positivity)
        have h1' := h ε hε
        have hcalc : ε * Real.exp (L * τ) = -v τ / 2 := by
          dsimp [ε]; field_simp [ne_of_gt (Real.exp_pos (L * τ))]
        linarith
      intro τ hτ
      exact ⟨hge0 v₁ τ (fun ε hε => (hpos_eps ε hε τ hτ).1),
             hge0 v₂ τ (fun ε hε => (hpos_eps ε hε τ hτ).2.1),
             hge0 v₃ τ (fun ε hε => (hpos_eps ε hε τ hτ).2.2)⟩
    have hv1_lb : ∀ τ ∈ Set.Icc 0 T,
        w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ ∧ 0 < v₁ τ := by
      let g₁ := fun τ => Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ
      have hdg₁ : ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt g₁ (Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
            (p.k_fs_p * S τ * v₂ τ + p.k_g_m * v₃ τ)) τ := by
        intro τ hτ
        exact ((hasDerivAt_exp_mul (p.k_uf_p + p.k_uf_m) τ).mul (hode τ hτ).1).congr_deriv (by ring)
      have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 T) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
          (f' := fun τ => Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
            (p.k_fs_p * S τ * v₂ τ + p.k_g_m * v₃ τ)) ?_ ?_ ?_
        · exact fun τ hτ => (hdg₁ τ hτ).continuousAt.continuousWithinAt
        · intro τ hτ; exact (hdg₁ τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
          have := (hSF τ hτ').1
          have := (hnn τ hτ').2.1
          have := (hnn τ hτ').2.2
          positivity
      intro τ hτ
      have hle : g₁ 0 ≤ g₁ τ := hg₁_mono ⟨le_refl 0, le_of_lt hT⟩ hτ hτ.1
      dsimp [g₁] at hle
      rw [hv10, mul_zero, Real.exp_zero, one_mul] at hle
      have hmul : w_Tol * Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) ≤ v₁ τ := by
        have h2' := mul_le_mul_of_nonneg_right hle
          (le_of_lt (Real.exp_pos (-(p.k_uf_p + p.k_uf_m) * τ)))
        have hexp_inv : Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
            Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) = 1 := by
          have hz : (p.k_uf_p + p.k_uf_m) * τ + -(p.k_uf_p + p.k_uf_m) * τ = 0 := by ring
          rw [← Real.exp_add, hz, Real.exp_zero]
        have h3' : Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ *
            Real.exp (-(p.k_uf_p + p.k_uf_m) * τ) = v₁ τ := by
          calc
            Real.exp ((p.k_uf_p + p.k_uf_m) * τ) * v₁ τ *
                Real.exp (-(p.k_uf_p + p.k_uf_m) * τ)
                = (Real.exp ((p.k_uf_p + p.k_uf_m) * τ) *
                    Real.exp (-(p.k_uf_p + p.k_uf_m) * τ)) * v₁ τ := by ring
            _ = 1 * v₁ τ := by rw [hexp_inv]
            _ = v₁ τ := one_mul _
        linarith
      exact ⟨hmul, lt_of_lt_of_le (mul_pos hw (Real.exp_pos _)) hmul⟩
    have hv23_pos : ∀ τ ∈ Set.Ioc 0 T, 0 < v₂ τ ∧ 0 < v₃ τ := by
      let g₂ := fun τ => Real.exp (M * τ) * v₂ τ
      let g₃ := fun τ => Real.exp (p.k_g_m * τ) * v₃ τ
      have hdg₂ : ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt g₂ (Real.exp (M * τ) * (p.k_uf_m * v₁ τ +
            (M - (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ)) * v₂ τ)) τ := by
        intro τ hτ
        exact ((hasDerivAt_exp_mul M τ).mul (hode τ hτ).2.1).congr_deriv (by ring)
      have hdg₃ : ∀ τ ∈ Set.Icc 0 T,
          HasDerivAt g₃ (Real.exp (p.k_g_m * τ) * (p.k_uf_p * v₁ τ)) τ := by
        intro τ hτ
        exact ((hasDerivAt_exp_mul p.k_g_m τ).mul (hode τ hτ).2.2).congr_deriv (by ring)
      have hg₂_smono : StrictMonoOn g₂ (Set.Icc 0 T) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
          (f' := fun τ => Real.exp (M * τ) * (p.k_uf_m * v₁ τ +
            (M - (p.k_fs_m + p.k_fs_p * S τ + p.k_fs_p * F τ)) * v₂ τ)) ?_ ?_ ?_
        · exact fun τ hτ => (hdg₂ τ hτ).continuousAt.continuousWithinAt
        · intro τ hτ; exact (hdg₂ τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have hτ' : τ ∈ Set.Icc 0 T := interior_subset hτ
          have h1' := (hv1_lb τ hτ').2
          have h2' := (hnn τ hτ').2.1
          have h3' := (hSF τ hτ').2.2
          exact mul_pos (Real.exp_pos _) (by nlinarith)
      have hg₃_smono : StrictMonoOn g₃ (Set.Icc 0 T) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T)
          (f' := fun τ => Real.exp (p.k_g_m * τ) * (p.k_uf_p * v₁ τ)) ?_ ?_ ?_
        · exact fun τ hτ => (hdg₃ τ hτ).continuousAt.continuousWithinAt
        · intro τ hτ; exact (hdg₃ τ (interior_subset hτ)).hasDerivWithinAt
        · intro τ hτ
          have h1' := (hv1_lb τ (interior_subset hτ)).2
          positivity
      intro τ hτ
      have hlt2 : g₂ 0 < g₂ τ :=
        hg₂_smono ⟨le_refl 0, le_of_lt hT⟩ ⟨le_of_lt hτ.1, hτ.2⟩ hτ.1
      have hlt3 : g₃ 0 < g₃ τ :=
        hg₃_smono ⟨le_refl 0, le_of_lt hT⟩ ⟨le_of_lt hτ.1, hτ.2⟩ hτ.1
      have hg20 : g₂ 0 = 0 := by dsimp [g₂]; rw [hv20]; simp
      have hg30 : g₃ 0 = 0 := by dsimp [g₃]; rw [hv30]; simp
      rw [hg20] at hlt2; rw [hg30] at hlt3
      exact ⟨pos_of_mul_pos_right hlt2 (le_of_lt (Real.exp_pos _)),
             pos_of_mul_pos_right hlt3 (le_of_lt (Real.exp_pos _))⟩
    exact ⟨hv1_lb, hv23_pos⟩

/-! ### Suite 5: Steady-State OST Optimization, Sharp `EFI_true` & Verbatim Errata 1a and 1b -/

/-- **Suite 5 (`solution_ost_exact_threshold_and_erratum1`)**:
    1. Exact first and second derivatives of the unified in-vitro steady-state objective `ssObj`
       (`f''(S) > 0`, strict convexity on all of `ℝ`), exact boundary slope
       `f'(0) = 1 - psi * P / (P + kappa)`.
    2. Exact algebraic factorization of the unconstrained stationary point `S*(psi)`:
       `S*(psi) = (sqrt P - sqrt(kappa / (psi - 1))) * (sqrt P + sqrt((psi - 1) * kappa))`,
       proving `f'(S*(psi)) = 0` and the sharp sign equivalence
       `S*(psi) > 0 <-> psi > 1 + kappa / P` (i.e. `w_Tol > EFI_true`).
    3. Exact global minimizer theorem on `[0, u_max * T]`:
       - When `psi <= 1 + kappa / P`, `f(S) > f(0)` for all `S > 0` (`OST_repaired = 0`).
       - When `psi > 1 + kappa / P`, `S_opt = min(S*(psi), u_max * T) > 0` strictly minimizes `f`
         on `[0, u_max * T]`.
    4. **Verbatim Erratum 1a (Sec. 3.4 L427–433, Conclusion L539, App. C4 L1233/L1249)**:
       for every `psi in (1, 1 + kappa / P)` (`EFI_paper < w_Tol < EFI_true`), BOTH `OST_paper_sec34`
       and `OST_paper_appC4` return a **strictly negative switching time** (`< 0`), concretely
       witnessed on `witnessTwoState` at `w_Tol = 5/2` (`psi = 5/4`, `EFI_paper = 2 < 5/2 < 4 =
       EFI_true`, paper's formula outputs `OST = -3/2 < 0`).
    5. **Verbatim Erratum 1b (App. C4 L1233–1234, L1245, L1249–1250)**: all five formulas in
       Appendix C4 omit `1 / u_max`, differing from Sec. 3.4 by factor `u_max` whenever `u_max != 1`
       (concrete witness at Fig. 3's `u_max = 1/5` [`0.2`]).
    6. Strict upper-bound property of the large-`psi` asymptote: `S*(psi) < S_asymp(psi)` for all
       `psi > 1`.
    7. Exact in-vivo linear objective theorem (`f_vivo(t_sw) = f_vivo(0) + (1 - psi) u_max t_sw`)
       confirming sharp threshold `EFI_vivo` and lifelong dosing (`OST = T`) when `w_Tol > EFI_vivo`. -/
theorem solution_ost_exact_threshold_and_erratum1 :
    -- (5a) Exact derivatives & strict convexity of ssObj
    (∀ (P κ ψ S : ℝ), 0 < P → 0 < κ → 0 < ψ →
      HasDerivAt (ssObj P κ ψ) (ssObjDeriv P κ ψ S) S ∧
      HasDerivAt (ssObjDeriv P κ ψ) (ssObjSecondDeriv P κ ψ S) S ∧
      0 < ssObjSecondDeriv P κ ψ S ∧
      ssObjDeriv P κ ψ 0 = 1 - ψ * P / (P + κ)) ∧
    -- (5b) Exact stationary point factorization, f'(S*) = 0, sharp sign threshold & strict asymptote bound
    (∀ (P κ ψ : ℝ), 0 < P → 0 < κ → 1 < ψ →
      ssObjDeriv P κ ψ (S_star P κ ψ) = 0 ∧
      S_star P κ ψ =
        (Real.sqrt P - Real.sqrt (κ / (ψ - 1))) * (Real.sqrt P + Real.sqrt ((ψ - 1) * κ)) ∧
      (0 < S_star P κ ψ ↔ 1 + κ / P < ψ) ∧
      (S_star P κ ψ < 0 ↔ ψ < 1 + κ / P) ∧
      S_star P κ ψ < S_asymp P κ ψ) ∧
    -- (5c) Exact global minimizer on [0, u_max * T]
    (∀ (P κ ψ u_max T : ℝ), 0 < P → 0 < κ → 0 < ψ → 0 < u_max → 0 < T →
      (ψ ≤ 1 + κ / P →
        OST_repaired P κ ψ u_max T = 0 ∧
        ∀ S ∈ Set.Ioc 0 (u_max * T), ssObj P κ ψ 0 < ssObj P κ ψ S) ∧
      (1 + κ / P < ψ →
        0 < OST_repaired P κ ψ u_max T ∧ OST_repaired P κ ψ u_max T ≤ T ∧
        ∀ S ∈ Set.Icc 0 (u_max * T), S ≠ u_max * OST_repaired P κ ψ u_max T →
          ssObj P κ ψ (u_max * OST_repaired P κ ψ u_max T) < ssObj P κ ψ S)) ∧
    -- (5d) VERBATIM ERRATUM 1a (general band + concrete witness on witnessTwoState)
    (∀ (P κ ψ u_max T : ℝ), 0 < P → 0 < κ → 0 < u_max → 0 < T →
      1 < ψ → ψ < 1 + κ / P →
      OST_paper_sec34 P κ ψ u_max T < 0 ∧ OST_paper_appC4 P κ ψ T < 0 ∧
      OST_repaired P κ ψ u_max T = 0) ∧
    (let p := witnessTwoState
     let ψ := ((5 : ℝ) / 2) / EFI_vitro2_paper p
     EFI_vitro2_paper p < (5 : ℝ) / 2 ∧ (5 : ℝ) / 2 < EFI_vitro2_true p ∧
     OST_paper_sec34 p.P_tot p.kappa1 ψ 1 10 = -(3 : ℝ) / 2 ∧
     OST_repaired p.P_tot p.kappa1 ψ 1 10 = 0) ∧
    -- (5e) VERBATIM ERRATUM 1b (missing 1/u_max in Appendix C4, witnessed at Fig. 3's u_max = 0.2)
    (let p := witnessTwoState
     OST_paper_sec34 p.P_tot p.kappa1 5 ((1 : ℝ) / 5) 20 = 15 / 2 ∧
     OST_paper_appC4 p.P_tot p.kappa1 5 20 = 3 / 2 ∧
     OST_paper_sec34 p.P_tot p.kappa1 5 ((1 : ℝ) / 5) 20 =
       5 * OST_paper_appC4 p.P_tot p.kappa1 5 20) ∧
    -- (5f) In-vivo exact linear objective & sharp EFI_vivo threshold (two-state & three-state)
    (∀ (p : TwoStateParams) (w_Tol u_max t_sw : ℝ), p.PosInVivo →
      ssObjVivo2 p w_Tol u_max t_sw =
        ssObjVivo2 p w_Tol u_max 0 + (1 - w_Tol / EFI_vivo2 p) * (u_max * t_sw)) ∧
    (∀ (p : ThreeStateParams) (w_Tol u_max t_sw : ℝ), p.PosInVivo →
      ssObjVivo3 p w_Tol u_max t_sw =
        ssObjVivo3 p w_Tol u_max 0 + (1 - w_Tol / EFI_vivo3 p) * (u_max * t_sw)) := by
  have hderiv : ∀ (P κ ψ S : ℝ), 0 < P → 0 < κ → 0 < ψ →
      HasDerivAt (ssObj P κ ψ) (ssObjDeriv P κ ψ S) S ∧
      HasDerivAt (ssObjDeriv P κ ψ) (ssObjSecondDeriv P κ ψ S) S ∧
      0 < ssObjSecondDeriv P κ ψ S ∧
      ssObjDeriv P κ ψ 0 = 1 - ψ * P / (P + κ) := by
    intro P κ ψ S hP hκ hψ
    have hq_pos : 0 < (S - P + κ) ^ 2 + 4 * κ * P := by nlinarith
    have hrt_pos : 0 < Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) := Real.sqrt_pos.mpr hq_pos
    have hsq : Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) ^ 2 = (S - P + κ) ^ 2 + 4 * κ * P :=
      Real.sq_sqrt (le_of_lt hq_pos)
    have hd_lin : HasDerivAt (fun x => x - P + κ) 1 S := by
      simpa using ((hasDerivAt_id S).sub_const P).add_const κ
    have hd_q : HasDerivAt (fun x => (x - P + κ) ^ 2 + 4 * κ * P) (2 * (S - P + κ)) S := by
      have h1 := hd_lin.pow 2
      simpa [mul_one, pow_one] using h1.add_const (4 * κ * P)
    have hd_rt : HasDerivAt (fun x => Real.sqrt ((x - P + κ) ^ 2 + 4 * κ * P))
        ((S - P + κ) / Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P)) S := by
      exact (hasDerivAt_sqrt_comp hd_q hq_pos).congr_deriv (by
        field_simp [ne_of_gt hrt_pos])
    have hd1 : HasDerivAt (ssObj P κ ψ) (ssObjDeriv P κ ψ S) S := by
      unfold ssObj ssObjDeriv
      exact ((hd_rt.sub hd_lin).const_mul (ψ / 2)).add (hasDerivAt_id S)
    have hd2 : HasDerivAt (ssObjDeriv P κ ψ) (ssObjSecondDeriv P κ ψ S) S := by
      unfold ssObjDeriv ssObjSecondDeriv
      have hdiv := hd_lin.div hd_rt (ne_of_gt hrt_pos)
      have hfull := ((hdiv.sub_const 1).const_mul (ψ / 2)).add_const 1
      refine hfull.congr_deriv ?_
      have hne : Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) ≠ 0 := ne_of_gt hrt_pos
      have hid : 1 * Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) -
          (S - P + κ) * ((S - P + κ) / Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P)) =
          4 * κ * P / Real.sqrt ((S - P + κ) ^ 2 + 4 * κ * P) := by
        rw [one_mul, ← mul_div_assoc, sub_div' hne, ← sq, hsq, ← sq]
        congr 1; ring
      rw [hid]
      field_simp [hne]
      ring
    have hpos2 : 0 < ssObjSecondDeriv P κ ψ S := by unfold ssObjSecondDeriv; positivity
    have hd0 : ssObjDeriv P κ ψ 0 = 1 - ψ * P / (P + κ) := by
      unfold ssObjDeriv
      have h0sq : (0 - P + κ) ^ 2 + 4 * κ * P = (P + κ) ^ 2 := by ring
      rw [h0sq, Real.sqrt_sq (by linarith)]
      field_simp [ne_of_gt (by linarith : 0 < P + κ)]; ring
    exact ⟨hd1, hd2, hpos2, hd0⟩
  have hstar : ∀ (P κ ψ : ℝ), 0 < P → 0 < κ → 1 < ψ →
      ssObjDeriv P κ ψ (S_star P κ ψ) = 0 ∧
      S_star P κ ψ =
        (Real.sqrt P - Real.sqrt (κ / (ψ - 1))) * (Real.sqrt P + Real.sqrt ((ψ - 1) * κ)) ∧
      (0 < S_star P κ ψ ↔ 1 + κ / P < ψ) ∧
      (S_star P κ ψ < 0 ↔ ψ < 1 + κ / P) ∧
      S_star P κ ψ < S_asymp P κ ψ := by
    intro P κ ψ hP hκ hψ
    have hψ1 : 0 < ψ - 1 := by linarith
    have hrtP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP
    have hrtκ : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ
    have hrtψ1 : 0 < Real.sqrt (ψ - 1) := Real.sqrt_pos.mpr hψ1
    set a := Real.sqrt (ψ - 1)
    have ha_pos : 0 < a := hrtψ1
    have ha_sq : a ^ 2 = ψ - 1 := Real.sq_sqrt (le_of_lt hψ1)
    have hψ_eq : ψ = 1 + a ^ 2 := by linarith
    have hrt_frac : Real.sqrt (κ * P / (ψ - 1)) = Real.sqrt κ * Real.sqrt P / a := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hκ)]
    have hη_star : S_star P κ ψ - P + κ = (ψ - 2) * (Real.sqrt κ * Real.sqrt P / a) := by
      unfold S_star; rw [hrt_frac]; ring
    have hrad_star : (S_star P κ ψ - P + κ) ^ 2 + 4 * κ * P =
        (ψ * (Real.sqrt κ * Real.sqrt P / a)) ^ 2 := by
      rw [hη_star]
      have h1 : (Real.sqrt κ * Real.sqrt P) ^ 2 = κ * P := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hκ), Real.sq_sqrt (le_of_lt hP)]
      have h2 : (ψ - 2) ^ 2 + 4 * a ^ 2 = ψ ^ 2 := by nlinarith [hψ_eq]
      field_simp [ne_of_gt ha_pos]
      nlinarith [h1, h2]
    have hrad_rt : Real.sqrt ((S_star P κ ψ - P + κ) ^ 2 + 4 * κ * P) =
        ψ * (Real.sqrt κ * Real.sqrt P / a) := by
      rw [hrad_star, Real.sqrt_sq (by positivity)]
    have hdf0 : ssObjDeriv P κ ψ (S_star P κ ψ) = 0 := by
      unfold ssObjDeriv
      rw [hrad_rt, hη_star]
      have hden : ψ * (Real.sqrt κ * Real.sqrt P / a) ≠ 0 := by positivity
      field_simp [hden, ne_of_gt ha_pos, ne_of_gt hrtκ, ne_of_gt hrtP]
      ring
    have hfact : S_star P κ ψ =
        (Real.sqrt P - Real.sqrt (κ / (ψ - 1))) * (Real.sqrt P + Real.sqrt ((ψ - 1) * κ)) := by
      unfold S_star
      rw [hrt_frac, Real.sqrt_div (le_of_lt hκ), Real.sqrt_mul (le_of_lt hψ1)]
      have hPsq : Real.sqrt P ^ 2 = P := Real.sq_sqrt (le_of_lt hP)
      have hκsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (le_of_lt hκ)
      change P - κ + (ψ - 2) * (Real.sqrt κ * Real.sqrt P / a) =
        (Real.sqrt P - Real.sqrt κ / a) * (Real.sqrt P + a * Real.sqrt κ)
      field_simp [ne_of_gt ha_pos]
      linear_combination -a * hPsq + a * hκsq + Real.sqrt κ * Real.sqrt P * hψ_eq
    have hpos_fac2 : 0 < Real.sqrt P + Real.sqrt ((ψ - 1) * κ) := by positivity
    have hiff_pos : 0 < S_star P κ ψ ↔ 1 + κ / P < ψ := by
      rw [hfact, mul_pos_iff_of_pos_right hpos_fac2, sub_pos]
      constructor
      · intro hlt
        have hsq : Real.sqrt (κ / (ψ - 1)) ^ 2 < Real.sqrt P ^ 2 := by
          nlinarith [Real.sqrt_nonneg (κ / (ψ - 1)), Real.sqrt_nonneg P]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hP)] at hsq
        have h1 : κ < P * (ψ - 1) := (div_lt_iff₀ hψ1).mp hsq
        have h2 : κ / P < ψ - 1 := (div_lt_iff₀ hP).mpr (by linarith)
        linarith
      · intro hgt
        have h1 : κ / P < ψ - 1 := by linarith
        have h2 : κ < P * (ψ - 1) := by
          have := (div_lt_iff₀ hP).mp h1; linarith
        have h3 : κ / (ψ - 1) < P := (div_lt_iff₀ hψ1).mpr h2
        exact Real.sqrt_lt_sqrt (by positivity) h3
    have hiff_neg : S_star P κ ψ < 0 ↔ ψ < 1 + κ / P := by
      have hsub_neg : S_star P κ ψ < 0 ↔ Real.sqrt P < Real.sqrt (κ / (ψ - 1)) := by
        rw [hfact]
        constructor
        · intro hlt; nlinarith
        · intro hlt; nlinarith
      rw [hsub_neg]
      constructor
      · intro hlt
        have hsq : Real.sqrt P ^ 2 < Real.sqrt (κ / (ψ - 1)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (κ / (ψ - 1)), Real.sqrt_nonneg P]
        rw [Real.sq_sqrt (le_of_lt hP), Real.sq_sqrt (by positivity)] at hsq
        have h1 : P * (ψ - 1) < κ := (lt_div_iff₀ hψ1).mp hsq
        have h2 : ψ - 1 < κ / P := (lt_div_iff₀ hP).mpr (by linarith)
        linarith
      · intro hlt
        have h1 : ψ - 1 < κ / P := by linarith
        have h2 : P * (ψ - 1) < κ := by
          have := (lt_div_iff₀ hP).mp h1; linarith
        have h3 : P < κ / (ψ - 1) := (lt_div_iff₀ hψ1).mpr h2
        exact Real.sqrt_lt_sqrt (le_of_lt hP) h3
    have hasymp : S_star P κ ψ < S_asymp P κ ψ := by
      unfold S_star S_asymp
      rw [hrt_frac]
      have hrt_rhs : Real.sqrt (κ * ψ * P) = Real.sqrt κ * Real.sqrt P * Real.sqrt ψ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (le_of_lt hκ)]; ring
      rw [hrt_rhs]
      have hcoeff : (ψ - 2) / a < Real.sqrt ψ := by
        rw [div_lt_iff₀ ha_pos]
        by_cases h2 : ψ ≤ 2
        · have : 0 < Real.sqrt ψ * a := by positivity
          linarith
        · push Not at h2
          have hsq_lt : (ψ - 2) ^ 2 < (Real.sqrt ψ * a) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith), ha_sq]; nlinarith
          have hprod_nn : 0 ≤ Real.sqrt ψ * a := mul_nonneg (Real.sqrt_nonneg ψ) (le_of_lt ha_pos)
          nlinarith
      have hmul := mul_lt_mul_of_pos_left hcoeff (mul_pos hrtκ hrtP)
      have hrew : (ψ - 2) * (Real.sqrt κ * Real.sqrt P / a) =
          Real.sqrt κ * Real.sqrt P * ((ψ - 2) / a) := by ring
      linarith
    exact ⟨hdf0, hfact, hiff_pos, hiff_neg, hasymp⟩
  refine ⟨hderiv, hstar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (5c) Global minimizer on [0, u_max * T]
    intro P κ ψ u_max T hP hκ hψ humax hT
    have hf'_smono : StrictMono (ssObjDeriv P κ ψ) :=
      strictMono_of_deriv_pos (fun S => by
        rw [(hderiv P κ ψ S hP hκ hψ).2.1.deriv]
        exact (hderiv P κ ψ S hP hκ hψ).2.2.1)
    refine ⟨?_, ?_⟩
    · intro hle
      have host : OST_repaired P κ ψ u_max T = 0 := by unfold OST_repaired; rw [if_pos hle]
      refine ⟨host, ?_⟩
      have hd0_nn : 0 ≤ ssObjDeriv P κ ψ 0 := by
        rw [(hderiv P κ ψ 0 hP hκ hψ).2.2.2]
        have h1 : ψ * P ≤ P + κ := by
          have := mul_le_mul_of_nonneg_right hle (le_of_lt hP)
          field_simp [ne_of_gt hP] at this; linarith
        have h2 : ψ * P / (P + κ) ≤ 1 := (div_le_one (by linarith)).mpr h1
        linarith
      have hf_smono : StrictMonoOn (ssObj P κ ψ) (Set.Ici 0) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
          (f' := ssObjDeriv P κ ψ) ?_ ?_ ?_
        · exact fun S _ => (hderiv P κ ψ S hP hκ hψ).1.continuousAt.continuousWithinAt
        · exact fun S _ => (hderiv P κ ψ S hP hκ hψ).1.hasDerivWithinAt
        · intro S hS
          have hSpos : 0 < S := by simpa [interior_Ici] using hS
          linarith [hf'_smono hSpos]
      intro S hS
      exact hf_smono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt hS.1)) hS.1
    · intro hgt
      have hψ1 : 1 < ψ := by have : 0 < κ / P := div_pos hκ hP; linarith
      have hs := hstar P κ ψ hP hκ hψ1
      have hSstar_pos : 0 < S_star P κ ψ := hs.2.2.1.mpr hgt
      have host_eq : OST_repaired P κ ψ u_max T = min (S_star P κ ψ / u_max) T := by
        unfold OST_repaired; rw [if_neg (not_le.mpr hgt)]
      have host_pos : 0 < OST_repaired P κ ψ u_max T := by
        rw [host_eq]; exact lt_min (div_pos hSstar_pos humax) hT
      have host_le : OST_repaired P κ ψ u_max T ≤ T := by
        rw [host_eq]; exact min_le_right _ _
      refine ⟨host_pos, host_le, ?_⟩
      intro S hS hSne
      set S_opt := u_max * OST_repaired P κ ψ u_max T
      have hSopt_eq : S_opt = min (S_star P κ ψ) (u_max * T) := by
        dsimp [S_opt]; rw [host_eq, mul_min_of_nonneg _ _ (le_of_lt humax)]
        rw [mul_div_cancel₀ _ (ne_of_gt humax)]
      have hSopt_le_star : S_opt ≤ S_star P κ ψ := by rw [hSopt_eq]; exact min_le_left _ _
      have hanti : StrictAntiOn (ssObj P κ ψ) (Set.Iic (S_star P κ ψ)) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic _)
          (f' := ssObjDeriv P κ ψ) ?_ ?_ ?_
        · exact fun x _ => (hderiv P κ ψ x hP hκ hψ).1.continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv P κ ψ x hP hκ hψ).1.hasDerivWithinAt
        · intro x hx
          have hxlt : x < S_star P κ ψ := by simpa [interior_Iic] using hx
          linarith [hf'_smono hxlt, hs.1]
      have hmono : StrictMonoOn (ssObj P κ ψ) (Set.Ici (S_star P κ ψ)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
          (f' := ssObjDeriv P κ ψ) ?_ ?_ ?_
        · exact fun x _ => (hderiv P κ ψ x hP hκ hψ).1.continuousAt.continuousWithinAt
        · exact fun x _ => (hderiv P κ ψ x hP hκ hψ).1.hasDerivWithinAt
        · intro x hx
          have hxgt : S_star P κ ψ < x := by simpa [interior_Ici] using hx
          linarith [hf'_smono hxgt, hs.1]
      rcases lt_or_gt_of_ne hSne with hlt | hgt'
      · exact hanti (Set.mem_Iic.mpr (le_trans (le_of_lt hlt) hSopt_le_star))
          (Set.mem_Iic.mpr hSopt_le_star) hlt
      · have hSopt_is_star : S_opt = S_star P κ ψ := by
          rw [hSopt_eq] at hgt' ⊢
          rcases min_cases (S_star P κ ψ) (u_max * T) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · exact hmin
          · exfalso; linarith [hS.2]
        rw [hSopt_is_star] at hgt' ⊢
        exact hmono (Set.mem_Ici.mpr (le_refl _)) (Set.mem_Ici.mpr (le_of_lt hgt')) hgt'
  · -- (5d) General Verbatim Erratum 1a band
    intro P κ ψ u_max T hP hκ humax hT hψ1 hψ_lt
    have hneg := (hstar P κ ψ hP hκ hψ1).2.2.2.1.mpr hψ_lt
    refine ⟨?_, ?_, ?_⟩
    · unfold OST_paper_sec34
      rw [if_neg (not_le.mpr hψ1)]
      exact lt_of_le_of_lt (min_le_left _ _) (div_neg_of_neg_of_pos hneg humax)
    · unfold OST_paper_appC4
      rw [if_neg (not_le.mpr hψ1)]
      exact lt_of_le_of_lt (min_le_left _ _) hneg
    · unfold OST_repaired
      rw [if_pos (le_of_lt hψ_lt)]
  · -- (5d) Concrete witness on witnessTwoState
    dsimp only
    have hkap : witnessTwoState.kappa1 = 1 := nonvacuous.2.2.2.2.2.1
    have hefi_p : EFI_vitro2_paper witnessTwoState = 2 := nonvacuous.2.2.2.2.2.2.1
    have hefi_t : EFI_vitro2_true witnessTwoState = 4 := nonvacuous.2.2.2.2.2.2.2.1
    have hP : witnessTwoState.P_tot = 1 := rfl
    rw [hkap, hefi_p, hefi_t, hP]
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · unfold OST_paper_sec34 S_star
      rw [if_neg (by norm_num)]
      have hrt : Real.sqrt (1 * 1 / ((5 : ℝ) / 2 / 2 - 1)) = 2 := by
        have h1 : (1 : ℝ) * 1 / ((5 : ℝ) / 2 / 2 - 1) = 2 ^ 2 := by norm_num
        rw [h1, Real.sqrt_sq (by norm_num)]
      rw [hrt]; norm_num
    · unfold OST_repaired
      rw [if_pos (by norm_num)]
  · -- (5e) Concrete witness for Verbatim Erratum 1b (u_max = 1/5)
    dsimp only
    have hkap : witnessTwoState.kappa1 = 1 := nonvacuous.2.2.2.2.2.1
    have hP : witnessTwoState.P_tot = 1 := rfl
    rw [hkap, hP]
    have hrt : Real.sqrt (1 * 1 / ((5 : ℝ) - 1)) = (1 : ℝ) / 2 := by
      have h1 : (1 : ℝ) * 1 / ((5 : ℝ) - 1) = ((1 : ℝ) / 2) ^ 2 := by norm_num
      rw [h1, Real.sqrt_sq (by norm_num)]
    have h1 : OST_paper_sec34 1 1 5 ((1 : ℝ) / 5) 20 = 15 / 2 := by
      unfold OST_paper_sec34 S_star
      rw [if_neg (by norm_num), hrt]; norm_num
    have h2 : OST_paper_appC4 1 1 5 20 = 3 / 2 := by
      unfold OST_paper_appC4 S_star
      rw [if_neg (by norm_num), hrt]; norm_num
    exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩
  · -- (5f) In-vivo 2-state linear objective
    intro p w_Tol u_max t_sw hp
    rcases hp with ⟨h1, h2, h3, h4, h5, h6, _⟩
    have hKuf : 0 < p.K_uf := div_pos h1 h2
    have hKfs : 0 < p.K_fs := div_pos h3 h4
    have hKg : 0 < p.K_g := div_pos h5 h6
    have hden : 0 < 1 + p.K_fs * p.K_uf * p.K_g := by positivity
    have hEFI : EFI_vivo2 p = (1 + p.K_fs * p.K_uf * p.K_g) / (p.K_fs * p.K_uf * p.K_g) := by
      unfold EFI_vivo2; field_simp [ne_of_gt hKuf, ne_of_gt hKfs, ne_of_gt hKg]; ring
    unfold ssObjVivo2
    rw [hEFI]
    field_simp [ne_of_gt hden, ne_of_gt hKuf, ne_of_gt hKfs, ne_of_gt hKg]
    ring
  · -- (5f) In-vivo 3-state linear objective
    intro p w_Tol u_max t_sw hp
    rcases hp with ⟨h1, h2, _, _, h5, h6, h7, h8, _⟩
    have hKui : 0 < p.K_ui := div_pos h1 h2
    have hKis : 0 < p.K_is := div_pos h5 h6
    have hKg : 0 < p.K_g := div_pos h7 h8
    have hden : 0 < 1 + p.K_is * p.K_ui * p.K_g := by positivity
    have hEFI : EFI_vivo3 p = (1 + p.K_is * p.K_ui * p.K_g) / (p.K_is * p.K_ui * p.K_g) := by
      unfold EFI_vivo3; field_simp [ne_of_gt hKui, ne_of_gt hKis, ne_of_gt hKg]; ring
    unfold ssObjVivo3
    rw [hEFI]
    field_simp [ne_of_gt hden, ne_of_gt hKui, ne_of_gt hKis, ne_of_gt hKg]
    ring

/-! ### Suite 6: Nonlinear `sqrt u` Optimal Control, Free Terminal Time & Verbatim Erratum 5b -/

/-- **Suite 6 (`solution_nonlinear_freetime_and_erratum5b`)**:
    1. **Nonlinear `sqrt u` Control Optimality & Continuity (Sec. 4.1, Appendix D)**:
       For every `u_max > 0` and `p_3 ∈ ℝ`, `nonlinearOptCtrl u_max p_3` lies in `[0, u_max]`, is
       the **unique** global maximizer of `nonlinearCtrlGain p_3 a = p_3 * sqrt(a) - a` over
       `a ∈ [0, u_max]` (strictly beating every `a ≠ u*`), achieves exact interior maximum
       `p_3^2 / 4` on `0 < p_3 < 2 sqrt(u_max)`, and is globally continuous in `p_3` (breaking the
       discontinuous Bang-Bang jump).
    2. **Verbatim Erratum 5b (Appendix D L1282)**:
       The printed maximum condition `(p_3 - 1) u = max_{a ∈ [0, u_max]} (p_3 sqrt(a) - a)` fails
       at the paper's own interior maximizer `u* = p_3^2 / 4` by exact residual
       `(p_3 - 2) * p_3^2 / 4` (nonzero for every interior `p_3 ≠ 2`, e.g., at `p_3 = 1, u_max = 1`,
       LHS `= 0 ≠ 1/4 =` RHS).
    3. **Free-Terminal-Time Hamiltonian Conservation & Transversality (Sec. 4.2, Appendix E)**:
       Along any trajectory satisfying the canonical state and adjoint ODEs with constant control `u`,
       `d/dt H_freeTime = 0` identically; at `t_free` where `p_2 = p_3 = 0` (forcing `u = 0` via
       Bang-Bang since `0 < 1`), the transversality condition `H_freeTime = 0` reduces identically
       to `(-k_uf^+ U + k_uf^- F) * p_1 = sigma`, uniquely determining
       `p_1(t_free) = sigma / (-k_uf^+ U + k_uf^- F) < 0` whenever `sigma > 0` and `U'(t_free) < 0`. -/
theorem solution_nonlinear_freetime_and_erratum5b :
    -- (6a) Exact unique global maximizer & continuity of nonlinearOptCtrl
    (∀ (u_max p3 : ℝ), 0 < u_max →
      0 ≤ nonlinearOptCtrl u_max p3 ∧ nonlinearOptCtrl u_max p3 ≤ u_max ∧
      (∀ a, 0 ≤ a → a ≤ u_max → a ≠ nonlinearOptCtrl u_max p3 →
        nonlinearCtrlGain p3 a < nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3)) ∧
      (0 < p3 → p3 < 2 * Real.sqrt u_max →
        nonlinearOptCtrl u_max p3 = p3 ^ 2 / 4 ∧
        nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3) = p3 ^ 2 / 4)) ∧
    (∀ (u_max : ℝ), 0 < u_max → Continuous (nonlinearOptCtrl u_max)) ∧
    -- (6b) VERBATIM ERRATUM 5b (Appendix D L1282)
    (∀ (u_max p3 : ℝ), 0 < u_max → 0 < p3 → p3 < 2 * Real.sqrt u_max →
      let u_star := nonlinearOptCtrl u_max p3
      nonlinearPrintedLHS p3 u_star - nonlinearCtrlGain p3 u_star = (p3 - 2) * p3 ^ 2 / 4 ∧
      (p3 ≠ 2 → nonlinearPrintedLHS p3 u_star ≠ nonlinearCtrlGain p3 u_star)) ∧
    (nonlinearPrintedLHS 1 (nonlinearOptCtrl 1 1) = 0 ∧
      nonlinearCtrlGain 1 (nonlinearOptCtrl 1 1) = (1 : ℝ) / 4) ∧
    -- (6c) Autonomous Hamiltonian conservation on constant-u segments (Appendix E)
    (∀ (p : TwoStateParams) (σ u t : ℝ) (U F S p1 p2 p3 : ℝ → ℝ),
      HasDerivAt U (-p.k_uf_p * U t + p.k_uf_m * F t) t →
      HasDerivAt F ((p.k_uf_p - p.k_fs_m) * U t - (p.k_uf_m + p.k_fs_m) * F t -
        p.k_fs_p * F t * S t + p.k_fs_m * p.P_tot) t →
      HasDerivAt S (-p.k_fs_m * U t - p.k_fs_m * F t - p.k_fs_p * F t * S t +
        p.k_fs_m * p.P_tot + u) t →
      HasDerivAt p1 (p.k_uf_p * p1 t - (p.k_uf_p - p.k_fs_m) * p2 t + p.k_fs_m * p3 t) t →
      HasDerivAt p2 (-p.k_uf_m * p1 t + (p.k_uf_m + p.k_fs_m + p.k_fs_p * S t) * p2 t +
        (p.k_fs_m + p.k_fs_p * S t) * p3 t) t →
      HasDerivAt p3 (p.k_fs_p * F t * p2 t + p.k_fs_p * F t * p3 t) t →
      HasDerivAt (fun s => H_freeTime p σ (U s) (F s) (S s) (p1 s) (p2 s) (p3 s) u) 0 t) ∧
    -- (6d) Free-terminal-time transversality exact reduction (Sec. 4.2, Appendix E)
    (∀ (p : TwoStateParams) (σ u_max U_f F_f S_f p1_f : ℝ),
      0 < σ → 0 < u_max → -p.k_uf_p * U_f + p.k_uf_m * F_f < 0 →
      bangBangControl u_max 0 = 0 ∧
      H_freeTime p σ U_f F_f S_f p1_f 0 0 (bangBangControl u_max 0) =
        (-p.k_uf_p * U_f + p.k_uf_m * F_f) * p1_f - σ ∧
      (H_freeTime p σ U_f F_f S_f p1_f 0 0 (bangBangControl u_max 0) = 0 ↔
        p1_f = σ / (-p.k_uf_p * U_f + p.k_uf_m * F_f)) ∧
      (H_freeTime p σ U_f F_f S_f p1_f 0 0 (bangBangControl u_max 0) = 0 → p1_f < 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (6a) Unique global maximizer of p3 * sqrt(a) - a
    intro u_max p3 humax
    have hrt_u : 0 < Real.sqrt u_max := Real.sqrt_pos.mpr humax
    have hsq_u : Real.sqrt u_max ^ 2 = u_max := Real.sq_sqrt (le_of_lt humax)
    have hrange : 0 ≤ nonlinearOptCtrl u_max p3 ∧ nonlinearOptCtrl u_max p3 ≤ u_max := by
      unfold nonlinearOptCtrl
      split_ifs with h1 h2
      · exact ⟨le_refl 0, le_of_lt humax⟩
      · push Not at h1
        refine ⟨by positivity, ?_⟩
        have hsq : p3 ^ 2 < (2 * Real.sqrt u_max) ^ 2 := by nlinarith
        nlinarith [hsq_u]
      · exact ⟨le_of_lt humax, le_refl u_max⟩
    have hstrict : ∀ a, 0 ≤ a → a ≤ u_max → a ≠ nonlinearOptCtrl u_max p3 →
        nonlinearCtrlGain p3 a < nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3) := by
      intro a ha0 ha1 hne
      have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0
      have hrt_a_le : Real.sqrt a ≤ Real.sqrt u_max := Real.sqrt_le_sqrt ha1
      have hrt_a_nn : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
      unfold nonlinearOptCtrl at hne ⊢
      by_cases h1 : p3 ≤ 0
      · rw [if_pos h1] at hne ⊢
        have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
        unfold nonlinearCtrlGain
        simp only [Real.sqrt_zero, mul_zero, sub_zero]
        nlinarith
      · rw [if_neg h1] at hne ⊢
        push Not at h1
        by_cases h2 : p3 < 2 * Real.sqrt u_max
        · rw [if_pos h2] at hne ⊢
          unfold nonlinearCtrlGain
          have hrt_opt : Real.sqrt (p3 ^ 2 / 4) = p3 / 2 := by
            have : p3 ^ 2 / 4 = (p3 / 2) ^ 2 := by ring
            rw [this, Real.sqrt_sq (by linarith)]
          rw [hrt_opt]
          have hrt_ne : Real.sqrt a ≠ p3 / 2 := by
            intro heq; apply hne; rw [← hsq_a, heq]; ring
          have hsq_pos : 0 < (Real.sqrt a - p3 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hrt_ne)
          nlinarith [hsq_a]
        · rw [if_neg h2] at hne ⊢
          push Not at h2
          unfold nonlinearCtrlGain
          have halt : a < u_max := lt_of_le_of_ne ha1 hne
          have hrt_lt : Real.sqrt a < Real.sqrt u_max := Real.sqrt_lt_sqrt ha0 halt
          have hdiff : (p3 * Real.sqrt u_max - u_max) - (p3 * Real.sqrt a - a) =
              (Real.sqrt u_max - Real.sqrt a) * (p3 - (Real.sqrt u_max + Real.sqrt a)) := by
            nlinarith [hsq_u, hsq_a]
          have hfac1 : 0 < Real.sqrt u_max - Real.sqrt a := by linarith
          have hfac2 : 0 < p3 - (Real.sqrt u_max + Real.sqrt a) := by linarith
          linarith [mul_pos hfac1 hfac2]
    have hint : 0 < p3 → p3 < 2 * Real.sqrt u_max →
        nonlinearOptCtrl u_max p3 = p3 ^ 2 / 4 ∧
        nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3) = p3 ^ 2 / 4 := by
      intro hp1 hp2
      have hu : nonlinearOptCtrl u_max p3 = p3 ^ 2 / 4 := by
        unfold nonlinearOptCtrl; rw [if_neg (not_le.mpr hp1), if_pos hp2]
      refine ⟨hu, ?_⟩
      rw [hu]; unfold nonlinearCtrlGain
      have hrt : Real.sqrt (p3 ^ 2 / 4) = p3 / 2 := by
        have : p3 ^ 2 / 4 = (p3 / 2) ^ 2 := by ring
        rw [this, Real.sqrt_sq (by linarith)]
      rw [hrt]; ring
    exact ⟨hrange.1, hrange.2, hstrict, hint⟩
  · -- (6a) Continuity of nonlinearOptCtrl
    intro u_max humax
    have hsq_u : Real.sqrt u_max ^ 2 = u_max := Real.sq_sqrt (le_of_lt humax)
    have hrew : nonlinearOptCtrl u_max =
        fun p3 => (min (max p3 0) (2 * Real.sqrt u_max)) ^ 2 / 4 := by
      ext p3
      unfold nonlinearOptCtrl
      split_ifs with h1 h2
      · rw [max_eq_right h1, min_eq_left (by positivity)]; ring
      · push Not at h1
        rw [max_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)]
      · push Not at h1 h2
        rw [max_eq_left (le_of_lt h1), min_eq_right h2]
        nlinarith [hsq_u]
    rw [hrew]
    exact (((continuous_id.max continuous_const).min continuous_const).pow 2).div_const 4
  · -- (6b) VERBATIM ERRATUM 5b
    intro u_max p3 humax hp1 hp2
    have hu : nonlinearOptCtrl u_max p3 = p3 ^ 2 / 4 := by
      unfold nonlinearOptCtrl; rw [if_neg (not_le.mpr hp1), if_pos hp2]
    have hgain : nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3) = p3 ^ 2 / 4 := by
      rw [hu]; unfold nonlinearCtrlGain
      have : p3 ^ 2 / 4 = (p3 / 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]; ring
    have hres : nonlinearPrintedLHS p3 (nonlinearOptCtrl u_max p3) -
        nonlinearCtrlGain p3 (nonlinearOptCtrl u_max p3) = (p3 - 2) * p3 ^ 2 / 4 := by
      rw [hgain, hu]; unfold nonlinearPrintedLHS; ring
    refine ⟨hres, ?_⟩
    intro hne2 heq
    rw [heq, sub_self] at hres
    have hnonzero : (p3 - 2) * p3 ^ 2 / 4 ≠ 0 :=
      div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne2) (pow_ne_zero 2 (ne_of_gt hp1))) (by norm_num)
    exact hnonzero hres.symm
  · -- Concrete witness for Erratum 5b at p3 = 1, u_max = 1
    have hopt : nonlinearOptCtrl 1 1 = (1 : ℝ) / 4 := by
      unfold nonlinearOptCtrl
      rw [if_neg (by norm_num), if_pos (by rw [Real.sqrt_one]; norm_num)]
      norm_num
    rw [hopt]
    refine ⟨by unfold nonlinearPrintedLHS; norm_num, ?_⟩
    unfold nonlinearCtrlGain
    have hrt : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
      have : (1 : ℝ) / 4 = ((1 : ℝ) / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    rw [hrt]; norm_num
  · -- (6c) Autonomous Hamiltonian conservation
    intro p σ u t U F S p1 p2 p3 hU hF hS hp1 hp2 hp3
    unfold H_freeTime H_vitro2
    have hterm1 := hp1.mul ((hU.const_mul (-p.k_uf_p)).add (hF.const_mul p.k_uf_m))
    have hterm2 := hp2.mul
      ((((hU.const_mul (p.k_uf_p - p.k_fs_m)).sub (hF.const_mul (p.k_uf_m + p.k_fs_m))).sub
        ((hF.const_mul p.k_fs_p).mul hS)).add_const (p.k_fs_m * p.P_tot))
    have hterm3 := hp3.mul
      (((((hU.const_mul (-p.k_fs_m)).sub (hF.const_mul p.k_fs_m)).sub
        ((hF.const_mul p.k_fs_p).mul hS)).add_const (p.k_fs_m * p.P_tot)).add_const u)
    have hall := (((hterm1.add hterm2).add hterm3).sub_const u).sub_const σ
    exact hall.congr_deriv (by simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
  · -- (6d) Free-terminal-time transversality reduction
    intro p σ u_max U_f F_f S_f p1_f hσ humax hUdot_neg
    have hbb : bangBangControl u_max 0 = 0 := by
      unfold bangBangControl; rw [if_neg (by norm_num)]
    have hH : H_freeTime p σ U_f F_f S_f p1_f 0 0 (bangBangControl u_max 0) =
        (-p.k_uf_p * U_f + p.k_uf_m * F_f) * p1_f - σ := by
      rw [hbb]; unfold H_freeTime H_vitro2; ring
    have hne : -p.k_uf_p * U_f + p.k_uf_m * F_f ≠ 0 := ne_of_lt hUdot_neg
    refine ⟨hbb, hH, ?_, ?_⟩
    · rw [hH, sub_eq_zero, eq_div_iff hne]; constructor <;> intro h <;> linarith
    · intro h0
      rw [hH] at h0
      have hp1 : p1_f = σ / (-p.k_uf_p * U_f + p.k_uf_m * F_f) := by
        rw [eq_div_iff hne]; linarith
      rw [hp1]
      exact div_neg_of_pos_of_neg hσ hUdot_neg

/-! ### Suite 7: Protein Aggregation Cascade (`n >= 2`), Verbatim Erratum 4 & Paper Witnesses -/

/-- Pure telescoping monomer conservation lemma for the sequential elongation cascade (`n >= 2`). -/
private lemma agg_cascade_monomer_balance (p : AggParams) (n : ℕ) (hn : 2 ≤ n) (agg : ℕ → ℝ) :
    aggFluxI p n agg + ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * aggRateIj p n agg j = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [aggFluxI, aggRateIj]
    ring
  | succ m hm ih =>
    have hIcc3 : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot3 : m + 1 ∉ Finset.Icc 3 m := by simp
    have hflux : aggFluxI p (m + 1) agg = aggFluxI p m agg +
        (p.k_e_m * agg (m + 1) - p.k_e_p * agg m * agg 1) := by
      unfold aggFluxI
      rw [hIcc3, Finset.sum_insert hnot3]
      simp only [Nat.add_sub_cancel]
      ring
    have hIcc2 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc2_m : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotm : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
    have hsum_step :
        ∑ j ∈ Finset.Icc 2 (m + 1), (j : ℝ) * aggRateIj p (m + 1) agg j =
        (∑ j ∈ Finset.Icc 2 m, (j : ℝ) * aggRateIj p m agg j) +
        (p.k_e_p * agg m * agg 1 - p.k_e_m * agg (m + 1)) := by
      rw [hIcc2, Finset.sum_insert hnot2, hIcc2_m, Finset.sum_insert hnotm, Finset.sum_insert hnotm]
      have hcong : ∑ j ∈ Finset.Icc 2 (m - 1), (j : ℝ) * aggRateIj p (m + 1) agg j =
          ∑ j ∈ Finset.Icc 2 (m - 1), (j : ℝ) * aggRateIj p m agg j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < m := by simp only [Finset.mem_Icc] at hj; omega
        unfold aggRateIj
        rw [if_neg (by omega), if_neg (by omega)]
      rw [hcong]
      have hterm_m1 : aggRateIj p (m + 1) agg (m + 1) =
          p.k_e_p * agg m * agg 1 - p.k_e_m * agg (m + 1) := by
        unfold aggRateIj; simp
      have hterm_m_new : aggRateIj p (m + 1) agg m =
          p.k_e_p * (agg (m - 1) - agg m) * agg 1 + p.k_e_m * (agg (m + 1) - agg m) := by
        unfold aggRateIj; rw [if_neg (by omega)]
      have hterm_m_old : aggRateIj p m agg m =
          p.k_e_p * agg (m - 1) * agg 1 - p.k_e_m * agg m := by
        unfold aggRateIj; simp
      rw [hterm_m1, hterm_m_new, hterm_m_old]
      push_cast
      ring
    linarith [hflux, hsum_step, ih]

/-- **Suite 7 (`solution_aggregation_cascade_and_erratum4`)**:
    1. **Exact Monomer Mass Conservation for Arbitrary Fibril Length `n >= 2` (Eq. L523–528,
       L1340–1348)**:
       `dU/dt + dF/dt + dI/dt + d(IS)/dt + sum_{j=2}^n j * d(I_j)/dt = 0` identically for EVERY
       `n >= 2` (and `d(IS)/dt + dS/dt = u`).
    2. **Verbatim Erratum 4 (Appendix F L1356–1373, concrete `n = 3` monomer-dimer-trimer cascade)**:
       - The true reduced Hamiltonian `H_agg3_true` differs from Appendix F's printed reduced
         Hamiltonian `H_agg3_printed` by
         `-k_if^- (2 I2 + 3 I3) * (p2 + p3) + p3 * (2 k_e^- I2 - 2 k_e^+ I^2 + k_e^- I3 - k_e^+ I2 I)`.
       - Consequently, Appendix F's printed adjoint ODEs (L1366–1372) omit exact non-vanishing
         terms driven directly by `p_3` (which equals `w_Tol > 0` at terminal time `t = T`!):
         * `p_2'` discrepancy: `+k_e^+ * p_3 * (4 I + I_2)`,
         * `q_2'` discrepancy: `+2 k_if^- (p_2 + p_3) + p_3 (k_e^+ I - 2 k_e^-)`,
         * `q_3'` discrepancy: `+3 k_if^- (p_2 + p_3) - k_e^- p_3`.
       - Simultaneously, the control-dependent term of `H_agg3_true` remains `(p_4 - 1) u`, so the
         repaired aggregation system STILL admits a Bang-Bang optimal control law governed by `p_4`.
    3. **Concrete Parameter Witnesses from Wang et al. (2024)**:
       Verifies exact rational values on `witnessTwoState`, `witnessThreeState` (`K_if = 0.1`, Fig. 4),
       `witnessAgg3` (Erratum 4 terminal-time adjoint discrepancies at `p_3 = w_Tol = 5`), and
       Fig. 2/3/5 parameter values (`gamma ∈ {1/2, 1, 2}`, `u_max ∈ {1/5, 2/5, 3/5, 4/5}`,
       `sigma ∈ {1/10, 1}`). -/
theorem solution_aggregation_cascade_and_erratum4 :
    -- (7a) Exact monomer & stabilizer conservation for arbitrary n >= 2
    (∀ (p : AggParams) (n : ℕ) (U F IS S u : ℝ) (agg : ℕ → ℝ),
      2 ≤ n →
      let dU := -p.k_ui_p * U + p.k_ui_m * agg 1
      let dF := p.k_if_p * agg 1 - p.k_if_m * F
      let dI := aggRateI p n U F IS S agg
      let dIS := p.k_is_p * agg 1 * S - p.k_is_m * IS
      let dS := -p.k_is_p * agg 1 * S + p.k_is_m * IS + u
      dU + dF + dI + dIS + (∑ j ∈ Finset.Icc 2 n, (j : ℝ) * aggRateIj p n agg j) = 0 ∧
      dIS + dS = u) ∧
    -- (7b) VERBATIM ERRATUM 4: exact Hamiltonian & adjoint discrepancies in Appendix F (n = 3)
    (∀ (p : AggParams) (U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u : ℝ),
      let aggFlux := 2 * p.k_e_m * I2 - 2 * p.k_e_p * I ^ 2 + (p.k_e_m * I3 - p.k_e_p * I2 * I)
      H_agg3_true p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u -
        H_agg3_printed p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u =
        -p.k_if_m * (2 * I2 + 3 * I3) * (p2 + p3) + p3 * aggFlux ∧
      HasDerivAt (fun x => -(H_agg3_true p U x ISI S I2 I3 p1 p2 p3 p4 q2 q3 u -
          H_agg3_printed p U x ISI S I2 I3 p1 p2 p3 p4 q2 q3 u))
        (p.k_e_p * p3 * (4 * I + I2)) I ∧
      HasDerivAt (fun x => -(H_agg3_true p U I ISI S x I3 p1 p2 p3 p4 q2 q3 u -
          H_agg3_printed p U I ISI S x I3 p1 p2 p3 p4 q2 q3 u))
        (2 * p.k_if_m * (p2 + p3) + p3 * (p.k_e_p * I - 2 * p.k_e_m)) I2 ∧
      HasDerivAt (fun x => -(H_agg3_true p U I ISI S I2 x p1 p2 p3 p4 q2 q3 u -
          H_agg3_printed p U I ISI S I2 x p1 p2 p3 p4 q2 q3 u))
        (3 * p.k_if_m * (p2 + p3) - p.k_e_m * p3) I3 ∧
      HasDerivAt (fun x => H_agg3_true p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 x) (p4 - 1) u) ∧
    -- (7c) Concrete terminal-time witness of Erratum 4 on witnessAgg3 (p(T) = (0,0,5,0), I=I2=1/2)
    (let p := witnessAgg3
     p.k_e_p * 5 * (4 * ((1 : ℝ) / 2) + (1 : ℝ) / 2) = 25 ∧
     2 * p.k_if_m * (0 + 5) + 5 * (p.k_e_p * ((1 : ℝ) / 2) - 2 * p.k_e_m) = 95 ∧
     3 * p.k_if_m * (0 + 5) - p.k_e_m * 5 = 145) ∧
    -- (7d) Concrete steady-state & dosage witnesses matching Wang et al. (2024) regimes
    (S_expected_vitro2 witnessTwoState ((1 : ℝ) / 2) = 3 / 2 ∧
     S_expected_vivo2 witnessTwoState 1 = 3 / 2 ∧
     S_expected_vivo2 witnessTwoState 2 = 3 ∧
     EFI_vivo2 witnessTwoState = 3 / 2 ∧
     EFI_vivo3 witnessThreeState = 3 / 2 ∧
     EFI_vitro3_paper witnessThreeState = 31 / 21 ∧
     EFI_vitro3_true witnessThreeState = 2201 / 840) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (7a) Exact monomer conservation for arbitrary n >= 2
    intro p n U F IS S u agg hn
    dsimp only
    have hbal := agg_cascade_monomer_balance p n hn agg
    refine ⟨?_, by ring⟩
    unfold aggRateI
    linarith
  · -- (7b) Verbatim Erratum 4 exact Hamiltonian & adjoint discrepancies (n = 3)
    intro p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 u
    dsimp only
    have hHdiff : ∀ (I' I2' I3' : ℝ),
        H_agg3_true p U I' ISI S I2' I3' p1 p2 p3 p4 q2 q3 u -
          H_agg3_printed p U I' ISI S I2' I3' p1 p2 p3 p4 q2 q3 u =
        -p.k_if_m * (2 * I2' + 3 * I3') * (p2 + p3) +
          p3 * (2 * p.k_e_m * I2' - 2 * p.k_e_p * I' ^ 2 +
            (p.k_e_m * I3' - p.k_e_p * I2' * I')) := by
      intro I' I2' I3'
      unfold H_agg3_true H_agg3_printed
      ring
    refine ⟨hHdiff I I2 I3, ?_, ?_, ?_, ?_⟩
    · have hfn : (fun x => -(H_agg3_true p U x ISI S I2 I3 p1 p2 p3 p4 q2 q3 u -
            H_agg3_printed p U x ISI S I2 I3 p1 p2 p3 p4 q2 q3 u)) =
          fun x => (2 * p.k_e_p * p3) * x ^ 2 + (p.k_e_p * p3 * I2) * x +
            (p.k_if_m * (2 * I2 + 3 * I3) * (p2 + p3) - p3 * (2 * p.k_e_m * I2 + p.k_e_m * I3)) := by
        ext x; rw [hHdiff x I2 I3]; ring
      rw [hfn]
      have hd1 := ((hasDerivAt_id I).pow 2).const_mul (2 * p.k_e_p * p3)
      have hd2 := (hasDerivAt_id I).const_mul (p.k_e_p * p3 * I2)
      exact ((hd1.add hd2).add_const _).congr_deriv (by simp; ring)
    · have hfn : (fun x => -(H_agg3_true p U I ISI S x I3 p1 p2 p3 p4 q2 q3 u -
            H_agg3_printed p U I ISI S x I3 p1 p2 p3 p4 q2 q3 u)) =
          fun x => (2 * p.k_if_m * (p2 + p3) + p3 * (p.k_e_p * I - 2 * p.k_e_m)) * x +
            (3 * p.k_if_m * I3 * (p2 + p3) + p3 * (2 * p.k_e_p * I ^ 2 - p.k_e_m * I3)) := by
        ext x; rw [hHdiff I x I3]; ring
      rw [hfn]; exact hasDerivAt_linear _ _ I2
    · have hfn : (fun x => -(H_agg3_true p U I ISI S I2 x p1 p2 p3 p4 q2 q3 u -
            H_agg3_printed p U I ISI S I2 x p1 p2 p3 p4 q2 q3 u)) =
          fun x => (3 * p.k_if_m * (p2 + p3) - p.k_e_m * p3) * x +
            (2 * p.k_if_m * I2 * (p2 + p3) - p3 * (2 * p.k_e_m * I2 - 2 * p.k_e_p * I ^ 2 -
              p.k_e_p * I2 * I)) := by
        ext x; rw [hHdiff I I2 x]; ring
      rw [hfn]; exact hasDerivAt_linear _ _ I3
    · have hfn : (fun x => H_agg3_true p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 x) =
          fun x => (p4 - 1) * x + H_agg3_true p U I ISI S I2 I3 p1 p2 p3 p4 q2 q3 0 := by
        ext x; unfold H_agg3_true; ring
      rw [hfn]; exact hasDerivAt_linear _ _ u
  · -- (7c) Concrete Erratum 4 witness
    dsimp only [witnessAgg3, witnessThreeState]
    norm_num
  · -- (7d) Concrete parameter witnesses
    unfold S_expected_vitro2 S_expected_vivo2 EFI_vivo2 EFI_vivo3
      EFI_vitro3_paper EFI_vitro3_true
      TwoStateParams.kappa1 TwoStateParams.K_uf TwoStateParams.K_fs TwoStateParams.K_g
      ThreeStateParams.kappa2 ThreeStateParams.K_uf_tilde ThreeStateParams.K_ui
      ThreeStateParams.K_if ThreeStateParams.K_is ThreeStateParams.K_g
      witnessTwoState witnessThreeState
    norm_num

end

end BioProblems.ProteinFoldingStabilizerOpt
