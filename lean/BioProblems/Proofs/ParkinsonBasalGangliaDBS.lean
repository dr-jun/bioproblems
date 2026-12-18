import BioProblems.Statements.ParkinsonBasalGangliaDBS

/-!
# Formal Proofs for Deep Brain Stimulation in a Computational Cortex-Thalamus-Basal Ganglia Network

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
6 verbatim-verified published mathematical errata for:

Hina Shaheen & Roderick Melnik (2021),
*Deep brain stimulation with a computational model for the cortex-thalamus-basal-ganglia system
and network dynamics of neurological disorders*,
arXiv:2112.03238 (q-bio.NC), Eqs. (1)-(21) and Tables 1-2 (`wileyNJD-AMA.tex`).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ParkinsonBasalGangliaDBS

noncomputable section

open Filter Topology

/-! ### Auxiliary Analytical Helpers -/

private lemma exp_eq_one_imp {x : ℝ} (h : Real.exp x = 1) : x = 0 :=
  Real.exp_injective (by simpa using h)

/-- Auxiliary smooth positive Bernoulli function `phi(u) = u / (1 - exp(-u))` extended by
    `phi(0) = 1`. Unifies Hodgkin-Huxley gating rate positivity, Erratum 2 global breakdown,
    repaired M-current time-constant ceiling, and GHK Ca^{2+} current monotonicity. -/
private def phiAux (u : ℝ) : ℝ :=
  if u = 0 then 1 else u / (1 - Real.exp (-u))

private lemma phiAux_pos (u : ℝ) : 0 < phiAux u := by
  unfold phiAux
  by_cases hu : u = 0
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have h1 : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

private lemma phiAux_gt_one_of_pos {u : ℝ} (hu : 0 < u) : 1 < phiAux u := by
  unfold phiAux
  simp only [ne_of_gt hu, ↓reduceIte]
  have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [one_lt_div (by linarith)]
  have hexp : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (by linarith)
  linarith

private lemma phiAux_lt_one_of_neg {u : ℝ} (hu : u < 0) : phiAux u < 1 := by
  unfold phiAux
  simp only [ne_of_lt hu, ↓reduceIte]
  have h1 : 1 < Real.exp (-u) := Real.one_lt_exp_iff.mpr (by linarith)
  rw [div_lt_one_of_neg (by linarith)]
  have hexp : -u + 1 < Real.exp (-u) := Real.add_one_lt_exp (by linarith)
  linarith

private lemma phiAux_hasDerivAt {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt phiAux ((1 - (1 + u) * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := by
  have hden : 1 - Real.exp (-u) ≠ 0 := by
    intro h
    have hneg : -u = 0 := exp_eq_one_imp (by linarith)
    exact hu (by linarith)
  have hnum : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id' u
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
    (hasDerivAt_neg u).exp
  have hbot : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (0 - Real.exp (-u) * (-1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub hexp
  have hquot : HasDerivAt (fun x : ℝ => x / (1 - Real.exp (-x)))
      ((1 * (1 - Real.exp (-u)) - u * (0 - Real.exp (-u) * (-1))) / (1 - Real.exp (-u)) ^ 2) u :=
    hnum.div hbot hden
  have hloc : phiAux =ᶠ[𝓝 u] (fun x : ℝ => x / (1 - Real.exp (-x))) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx
    unfold phiAux
    simp [hx]
  exact (hquot.congr_of_eventuallyEq hloc).congr_deriv (by ring)

private lemma phiAux_deriv_pos {u : ℝ} (hu : u ≠ 0) :
    0 < (1 - (1 + u) * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2 := by
  have hden : 1 - Real.exp (-u) ≠ 0 := by
    intro h
    exact hu (by linarith [exp_eq_one_imp (show Real.exp (-u) = 1 by linarith)])
  have hden2 : 0 < (1 - Real.exp (-u)) ^ 2 := sq_pos_of_ne_zero hden
  have hexp : u + 1 < Real.exp u := Real.add_one_lt_exp hu
  have hmul : (1 + u) * Real.exp (-u) < 1 := by
    have hp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    have h1 : (1 + u) * Real.exp (-u) < Real.exp u * Real.exp (-u) :=
      mul_lt_mul_of_pos_right (by linarith) hp
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    exact h1
  exact div_pos (by linarith) hden2

private lemma phiAux_strictMono : StrictMono phiAux := by
  have hmono_pos : StrictMonoOn phiAux (Set.Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
    · intro x hx
      exact (phiAux_hasDerivAt (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(phiAux_hasDerivAt (ne_of_gt hx)).deriv]
      exact phiAux_deriv_pos (ne_of_gt hx)
  have hmono_neg : StrictMonoOn phiAux (Set.Iio 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iio (0 : ℝ))
    · intro x hx
      exact (phiAux_hasDerivAt (ne_of_lt hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iio] at hx
      rw [(phiAux_hasDerivAt (ne_of_lt hx)).deriv]
      exact phiAux_deriv_pos (ne_of_lt hx)
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact hmono_neg ha hb hab
    · simpa [phiAux] using phiAux_lt_one_of_neg ha
    · exact lt_trans (phiAux_lt_one_of_neg ha) (phiAux_gt_one_of_pos hb)
  · simpa [phiAux] using phiAux_gt_one_of_pos hab
  · exact hmono_pos ha (lt_trans ha hab) hab

private lemma phiAux_tendsto_zero : Tendsto phiAux (𝓝 0) (𝓝 1) := by
  have hder : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_neg (0 : ℝ)).exp
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (0 - Real.exp (-0) * (-1)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1
    exact h2.congr_deriv (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope.mp hder
  have hinv : Tendsto (fun x : ℝ => ((1 - Real.exp (-x)) / x)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => (1 - Real.exp (-x)) / x) (𝓝[≠] 0) (𝓝 1) := by
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x _
      simp [slope_def_field, div_eq_inv_mul]
    simpa using h0.inv₀ (by norm_num)
  have hphi_punct : Tendsto phiAux (𝓝[≠] 0) (𝓝 1) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    unfold phiAux
    simp only [hx', ↓reduceIte]
    field_simp
  rw [Metric.tendsto_nhds] at hphi_punct ⊢
  intro ε hε
  have hmem := hphi_punct ε hε
  rw [eventually_nhdsWithin_iff] at hmem
  filter_upwards [hmem] with x hx
  by_cases h0 : x = 0
  · subst h0
    simpa [phiAux] using hε
  · exact hx h0

private lemma phiAux_add_neg_gt_two {u : ℝ} (hu : u ≠ 0) :
    2 < phiAux u + phiAux (-u) := by
  suffices hpos : ∀ t : ℝ, 0 < t → 2 < phiAux t + phiAux (-t) by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have h := hpos (-u) (by linarith)
      simpa [add_comm] using h
    · exact hpos u hgt
  intro t ht
  have h1 : phiAux t = t / (1 - Real.exp (-t)) := by unfold phiAux; simp [ne_of_gt ht]
  have h2 : phiAux (-t) = t / (Real.exp t - 1) := by
    unfold phiAux
    simp only [neg_eq_zero, ne_of_gt ht, ↓reduceIte, neg_neg]
    have hden : 1 - Real.exp t = -(Real.exp t - 1) := by ring
    rw [hden, neg_div_neg_eq]
  have hsum : phiAux t + phiAux (-t) = t * (Real.exp t + 1) / (Real.exp t - 1) := by
    rw [h1, h2]
    have he1 : 1 - Real.exp (-t) ≠ 0 := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht); linarith
    have he2 : Real.exp t - 1 ≠ 0 := by
      have := Real.one_lt_exp_iff.mpr ht; linarith
    have hprod : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [he1, he2]
    nlinarith [hprod]
  rw [hsum]
  have he2 : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht]
  rw [lt_div_iff₀ he2]
  -- Show g(t) = (t - 2) * exp t + (t + 2) > 0 for t > 0 via g(0) = 0, g'(0) = 0, g''(t) = t * exp t > 0
  let g : ℝ → ℝ := fun x => (x - 2) * Real.exp x + (x + 2)
  let g' : ℝ → ℝ := fun x => (x - 1) * Real.exp x + 1
  have hg'_deriv : ∀ x : ℝ, HasDerivAt g' (x * Real.exp x) x := by
    intro x
    have h := (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))).mul
      (Real.hasDerivAt_exp x)).add (hasDerivAt_const x (1 : ℝ))
    exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have h := (((hasDerivAt_id' x).sub (hasDerivAt_const x (2 : ℝ))).mul
      (Real.hasDerivAt_exp x)).add ((hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ)))
    exact h.congr_deriv (by simp [g']; ring)
  have hg'_mono : StrictMonoOn g' (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    · intro x _; exact (hg'_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg'_deriv x).deriv]
      exact mul_pos hx (Real.exp_pos x)
  have hg'_pos : ∀ x : ℝ, 0 < x → 0 < g' x := by
    intro x hx
    have h0 : g' 0 = 0 := by simp [g']
    have hlt := hg'_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt hx)) hx
    linarith
  have hg_mono : StrictMonoOn g (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
    · intro x _; exact (hg_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hg_deriv x).deriv]
      exact hg'_pos x hx
  have hg_pos : 0 < g t := by
    have h0 : g 0 = 0 := by simp [g]
    have hlt := hg_mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr (le_of_lt ht)) ht
    linarith
  dsimp only [g] at hg_pos
  linarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h3 : (1 - x) * Real.exp x ≤ 1 := by
    calc
      (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
        mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos x))
      _ = Real.exp (-x + x) := (Real.exp_add _ _).symm
      _ = 1 := by simp
  rw [← one_div, le_div_iff₀ h1]
  linarith

private lemma wcSigmoid_hasDerivAt (b θ x : ℝ) :
    HasDerivAt (wcSigmoid b θ) (wcSigmoidDeriv b θ x) x := by
  unfold wcSigmoid wcSigmoidDeriv
  have hpos : 0 < 1 + Real.exp (-b * (x - θ)) := by positivity
  have hinner : HasDerivAt (fun u : ℝ => -b * (u - θ)) (-b) x := by
    have h := ((hasDerivAt_id' x).sub (hasDerivAt_const x θ)).const_mul (-b)
    exact h.congr_deriv (by ring)
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-b * (u - θ)))
      (Real.exp (-b * (x - θ)) * (-b)) x :=
    hinner.exp
  have hden : HasDerivAt (fun u : ℝ => 1 + Real.exp (-b * (u - θ)))
      (0 + Real.exp (-b * (x - θ)) * (-b)) x :=
    (hasDerivAt_const x (1 : ℝ)).add hexp
  have hquot : HasDerivAt (fun u : ℝ => 1 / (1 + Real.exp (-b * (u - θ))))
      ((0 * (1 + Real.exp (-b * (x - θ))) - 1 * (0 + Real.exp (-b * (x - θ)) * (-b))) /
        (1 + Real.exp (-b * (x - θ))) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div hden (ne_of_gt hpos)
  have hsub := hquot.sub (hasDerivAt_const x (wcShift b θ))
  exact hsub.congr_deriv (by ring)

private lemma wcSigmoid_bounds (b θ x : ℝ) :
    -wcShift b θ < wcSigmoid b θ x ∧ wcSigmoid b θ x < 1 - wcShift b θ := by
  unfold wcSigmoid
  have hexp : 0 < Real.exp (-b * (x - θ)) := Real.exp_pos _
  have h1 : 0 < 1 / (1 + Real.exp (-b * (x - θ))) := by positivity
  have h2 : 1 / (1 + Real.exp (-b * (x - θ))) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma wcSigmoidDeriv_bounds {b : ℝ} (hb : 0 < b) (θ x : ℝ) :
    0 < wcSigmoidDeriv b θ x ∧ wcSigmoidDeriv b θ x ≤ b / 4 := by
  unfold wcSigmoidDeriv
  have he : 0 < Real.exp (-b * (x - θ)) := Real.exp_pos _
  have hpos : 0 < b * Real.exp (-b * (x - θ)) / (1 + Real.exp (-b * (x - θ))) ^ 2 := by positivity
  have hle : b * Real.exp (-b * (x - θ)) / (1 + Real.exp (-b * (x - θ))) ^ 2 ≤ b / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hsq : 0 ≤ (1 - Real.exp (-b * (x - θ))) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨hpos, hle⟩

private lemma wcSigmoid_strictMono {b : ℝ} (hb : 0 < b) (θ : ℝ) :
    StrictMono (wcSigmoid b θ) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(wcSigmoid_hasDerivAt b θ x).deriv]
  exact (wcSigmoidDeriv_bounds hb θ x).1

/-! ### Theorem 1: HH Gating Invariance, Exponential Contraction & Verbatim Errata 1a, 2, 3 -/

/-- **Suite 1 (Eqs. 6-7 & Table 1)**:
    1. Universal gating ODE invariance `[0, 1]` and exponential contraction for any `alpha, beta > 0`;
    2. Strict positivity of all repaired Table 1 rates, Kir strict monotonicity, exact Boltzmann
       collapse `M_inf_repaired(V) = 1 / (1 + exp(-(V + 30) / 9))`, and sharp global time-constant
       ceiling `tau_M_repaired(V) < 5000 / (9 * Q)` for all `V != -30`;
    3. **Verbatim Erratum 1a (Table 1, lines 194-195)**: `beta_M_printed = -alpha_M`, making
       `alpha_M + beta_M_printed = 0` identically for every `V : R`;
    4. **Verbatim Erratum 2 (Table 1, line 192)**: for EVERY `V != -54, -27`,
       `beta_m_printed(V) < 0`, `alpha_m(V) + beta_m_printed(V) > 0`, `m_inf_printed(V) > 1`,
       and boundary escape `gatingRHS(alpha_m, beta_m_printed, 1) > 0`;
    5. **Verbatim Erratum 3 (Table 1, line 193)**: `alpha_n_printed(V) < 0` for all `V < -54`,
       `alpha_n_printed(V) > 0` for all `V > -54`, unphysical `n_inf_printed(-55) < 0`, negative
       decay time `tau_n_printed(-54.002) < 0` with `n_inf_printed(-54.002) > 1`, and existence
       (by IVT) of a physiological-range singularity `V* in (-55, -54.002)` where
       `alpha_n_printed(V*) + beta_n(V*) = 0`. -/
theorem solution_hh_gating_invariance_contraction_and_errata1_2_3 :
    (∀ α β : ℝ, 0 < α → 0 < β →
      0 < gatingInf α β ∧ gatingInf α β < 1 ∧ 0 < gatingTau α β ∧
      (∀ x : ℝ, gatingRHS α β x = α * (1 - x) - β * x) ∧
      0 < gatingRHS α β 0 ∧ gatingRHS α β 1 < 0 ∧
      (∀ x0 t : ℝ, HasDerivAt (gatingClampedSol α β x0)
        (gatingRHS α β (gatingClampedSol α β x0 t)) t) ∧
      (∀ x0 t : ℝ, 0 ≤ x0 → x0 ≤ 1 → 0 ≤ t →
        0 ≤ gatingClampedSol α β x0 t ∧ gatingClampedSol α β x0 t ≤ 1) ∧
      (∀ x1 x2 t : ℝ,
        |gatingClampedSol α β x1 t - gatingClampedSol α β x2 t| =
          Real.exp (-t / gatingTau α β) * |x1 - x2|)) ∧
    ((∀ V : ℝ, V ≠ -54 → 0 < alphaM V) ∧
     (∀ V : ℝ, V ≠ -27 → 0 < betaM_repaired V) ∧
     (∀ V : ℝ, 0 < alphaH V ∧ 0 < betaH V ∧ 0 < betaN V) ∧
     (∀ V : ℝ, V ≠ -52 → 0 < alphaN_repaired V) ∧
     (∀ V : ℝ, 0 < aInfKir V ∧ aInfKir V < 1) ∧
     StrictAnti aInfKir ∧ aInfKir (-102) = 1 / 2 ∧
     (∀ Q V : ℝ, 0 < Q → V ≠ -30 →
       0 < alphaM_curr Q V ∧ 0 < betaM_curr_repaired Q V ∧
       gatingInf (alphaM_curr Q V) (betaM_curr_repaired Q V) = mInfBoltzmann V ∧
       0 < gatingTau (alphaM_curr Q V) (betaM_curr_repaired Q V) ∧
       gatingTau (alphaM_curr Q V) (betaM_curr_repaired Q V) < 5000 / (9 * Q))) ∧
    (∀ Q V : ℝ, alphaM_curr Q V + betaM_curr_printed Q V = 0) ∧
    (∀ V : ℝ, V ≠ -54 → V ≠ -27 →
      betaM_printed V < 0 ∧
      0 < alphaM V + betaM_printed V ∧
      1 < gatingInf (alphaM V) (betaM_printed V) ∧
      0 < gatingRHS (alphaM V) (betaM_printed V) 1) ∧
    ((∀ V : ℝ, V < -54 → alphaN_printed V < 0) ∧
     (∀ V : ℝ, -54 < V → 0 < alphaN_printed V) ∧
     0 < alphaN_printed (-55) + betaN (-55) ∧
     gatingInf (alphaN_printed (-55)) (betaN (-55)) < 0 ∧
     alphaN_printed (-54 - 1 / 500) + betaN (-54 - 1 / 500) < 0 ∧
     gatingTau (alphaN_printed (-54 - 1 / 500)) (betaN (-54 - 1 / 500)) < 0 ∧
     1 < gatingInf (alphaN_printed (-54 - 1 / 500)) (betaN (-54 - 1 / 500)) ∧
     ∃ Vstar : ℝ, -55 < Vstar ∧ Vstar < -54 - 1 / 500 ∧
       alphaN_printed Vstar + betaN Vstar = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Universal gating invariance and contraction
    intro α β hα hβ
    have hsum : 0 < α + β := by linarith
    have hinf_pos : 0 < gatingInf α β := div_pos hα hsum
    have hinf_lt : gatingInf α β < 1 := by
      unfold gatingInf
      rw [div_lt_one hsum]
      linarith
    have htau_pos : 0 < gatingTau α β := div_pos one_pos hsum
    have hrhs_eq : ∀ x : ℝ, gatingRHS α β x = α * (1 - x) - β * x := by
      intro x
      unfold gatingRHS gatingInf gatingTau
      field_simp [ne_of_gt hsum]
      ring
    refine ⟨hinf_pos, hinf_lt, htau_pos, hrhs_eq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrhs_eq]; linarith
    · rw [hrhs_eq]; linarith
    · intro x0 t
      unfold gatingClampedSol
      have hlin : HasDerivAt (fun s : ℝ => -s / gatingTau α β) (-(1 / gatingTau α β)) t := by
        have h := (hasDerivAt_neg t).div_const (gatingTau α β)
        exact h.congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / gatingTau α β))
          (Real.exp (-t / gatingTau α β) * (-(1 / gatingTau α β))) t :=
        hlin.exp
      have htot := (hasDerivAt_const t (gatingInf α β)).add (hexp.const_mul (x0 - gatingInf α β))
      refine htot.congr_deriv ?_
      unfold gatingRHS
      field_simp [ne_of_gt htau_pos]
      ring
    · intro x0 t hx0 hx1 ht
      unfold gatingClampedSol
      have hexp_le : Real.exp (-t / gatingTau α β) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt htau_pos)
      have hexp_pos : 0 < Real.exp (-t / gatingTau α β) := Real.exp_pos _
      set e := Real.exp (-t / gatingTau α β)
      have hcomb : gatingInf α β + (x0 - gatingInf α β) * e =
          (1 - e) * gatingInf α β + e * x0 := by ring
      rw [hcomb]
      constructor <;> nlinarith
    · intro x1 x2 t
      unfold gatingClampedSol
      have hdiff :
          gatingInf α β + (x1 - gatingInf α β) * Real.exp (-t / gatingTau α β) -
            (gatingInf α β + (x2 - gatingInf α β) * Real.exp (-t / gatingTau α β)) =
            Real.exp (-t / gatingTau α β) * (x1 - x2) := by ring
      rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
  · -- Part 2: Repaired Table 1 rates, Kir monotonicity, M-current Boltzmann collapse & ceiling
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro V hV
      have hu : (V + 54) / 4 ≠ 0 := by intro h; apply hV; linarith
      have heq : alphaM V = ((128 : ℝ) / 100) * phiAux ((V + 54) / 4) := by
        unfold alphaM phiAux
        simp only [hu, ↓reduceIte]
        have hneg : -((V + 54) / 4) = -(V + 54) / 4 := by ring
        rw [hneg]
        ring
      rw [heq]
      exact mul_pos (by norm_num) (phiAux_pos _)
    · intro V hV
      have hu : -((V + 27) / 5) ≠ 0 := by intro h; apply hV; linarith
      have heq : betaM_repaired V = ((14 : ℝ) / 10) * phiAux (-((V + 27) / 5)) := by
        unfold betaM_repaired phiAux
        simp only [hu, ↓reduceIte, neg_neg]
        have hden : 1 - Real.exp ((V + 27) / 5) = -(Real.exp ((V + 27) / 5) - 1) := by ring
        rw [hden, neg_div_neg_eq]
        ring
      rw [heq]
      exact mul_pos (by norm_num) (phiAux_pos _)
    · intro V
      unfold alphaH betaH betaN
      exact ⟨by positivity, by positivity, by positivity⟩
    · intro V hV
      have hu : (V + 52) / 5 ≠ 0 := by intro h; apply hV; linarith
      have heq : alphaN_repaired V = ((16 : ℝ) / 100) * phiAux ((V + 52) / 5) := by
        unfold alphaN_repaired phiAux
        simp only [hu, ↓reduceIte]
        have hneg : -((V + 52) / 5) = -(V + 52) / 5 := by ring
        rw [hneg]
        ring
      rw [heq]
      exact mul_pos (by norm_num) (phiAux_pos _)
    · intro V
      unfold aInfKir
      have he : 0 < Real.exp ((V + 102) / 13) := Real.exp_pos _
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    · intro V1 V2 hlt
      unfold aInfKir
      have hexp : Real.exp ((V1 + 102) / 13) < Real.exp ((V2 + 102) / 13) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    · unfold aInfKir
      norm_num
    · intro Q V hQ hV
      set u : ℝ := (V + 30) / 9
      have hu : u ≠ 0 := by intro h; apply hV; dsimp only [u] at h; linarith
      have ha_eq : alphaM_curr Q V = (9 * Q / 10000) * phiAux u := by
        unfold alphaM_curr phiAux
        simp only [hu, ↓reduceIte]
        have hneg : -u = -(V + 30) / 9 := by dsimp only [u]; ring
        rw [hneg]
        dsimp only [u]
        ring
      have hb_eq : betaM_curr_repaired Q V = (9 * Q / 10000) * phiAux (-u) := by
        unfold betaM_curr_repaired phiAux
        have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
        simp only [hnu, ↓reduceIte, neg_neg]
        have hden : 1 - Real.exp u = -(Real.exp u - 1) := by ring
        rw [hden, neg_div_neg_eq]
        dsimp only [u]
        ring
      have ha_pos : 0 < alphaM_curr Q V := by
        rw [ha_eq]; exact mul_pos (by positivity) (phiAux_pos u)
      have hb_pos : 0 < betaM_curr_repaired Q V := by
        rw [hb_eq]; exact mul_pos (by positivity) (phiAux_pos (-u))
      have hboltz : gatingInf (alphaM_curr Q V) (betaM_curr_repaired Q V) = mInfBoltzmann V := by
        unfold gatingInf mInfBoltzmann
        rw [ha_eq, hb_eq]
        have hscale : 9 * Q / 10000 ≠ 0 := ne_of_gt (by positivity)
        have hratio : phiAux (-u) = Real.exp (-u) * phiAux u := by
          unfold phiAux
          have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
          simp only [hu, hnu, ↓reduceIte, neg_neg]
          have h1 : 1 - Real.exp (-u) ≠ 0 := by
            intro h; exact hu (by linarith [exp_eq_one_imp (show Real.exp (-u) = 1 by linarith)])
          have h2 : 1 - Real.exp u ≠ 0 := by
            intro h; exact hu (exp_eq_one_imp (by linarith))
          have hprod : Real.exp u * Real.exp (-u) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          field_simp [h1, h2]
          nlinarith [hprod]
        rw [hratio]
        have hphi_ne : phiAux u ≠ 0 := ne_of_gt (phiAux_pos u)
        have hneg : -u = -(V + 30) / 9 := by dsimp only [u]; ring
        rw [← hneg]
        have h1pe : 1 + Real.exp (-u) ≠ 0 := by positivity
        field_simp [hscale, hphi_ne, h1pe]
      have htau_pos : 0 < gatingTau (alphaM_curr Q V) (betaM_curr_repaired Q V) :=
        div_pos one_pos (by linarith)
      have htau_lt : gatingTau (alphaM_curr Q V) (betaM_curr_repaired Q V) < 5000 / (9 * Q) := by
        unfold gatingTau
        rw [ha_eq, hb_eq]
        have hsum_gt : 2 * (9 * Q / 10000) <
            (9 * Q / 10000) * phiAux u + (9 * Q / 10000) * phiAux (-u) := by
          have h2 := phiAux_add_neg_gt_two hu
          nlinarith [show (0 : ℝ) < 9 * Q / 10000 by positivity]
        have hlt := one_div_lt_one_div_of_lt (show (0 : ℝ) < 2 * (9 * Q / 10000) by positivity) hsum_gt
        have hsimp : 1 / (2 * (9 * Q / 10000)) = 5000 / (9 * Q) := by
          field_simp [ne_of_gt hQ]
          ring
        linarith
      exact ⟨ha_pos, hb_pos, hboltz, htau_pos, htau_lt⟩
  · -- Part 3: Verbatim Erratum 1a (alpha_M + beta_M_printed = 0 identically)
    intro Q V
    unfold alphaM_curr betaM_curr_printed
    ring
  · -- Part 4: Verbatim Erratum 2 (beta_m_printed < 0 and m_inf_printed > 1 for ALL V != -54, -27)
    intro V hV54 hV27
    have hu1 : (V + 54) / 4 ≠ 0 := by intro h; apply hV54; linarith
    have hu2 : (V + 27) / 4 ≠ 0 := by intro h; apply hV27; linarith
    have ha_eq : alphaM V = ((128 : ℝ) / 100) * phiAux ((V + 54) / 4) := by
      unfold alphaM phiAux
      simp only [hu1, ↓reduceIte]
      have hneg : -((V + 54) / 4) = -(V + 54) / 4 := by ring
      rw [hneg]
      ring
    have hb_eq : betaM_printed V = -((112 : ℝ) / 100) * phiAux ((V + 27) / 4) := by
      unfold betaM_printed phiAux
      simp only [hu2, ↓reduceIte]
      have hneg : -((V + 27) / 4) = -(V + 27) / 4 := by ring
      rw [hneg]
      have hden : -1 + Real.exp (-(V + 27) / 4) = -(1 - Real.exp (-(V + 27) / 4)) := by ring
      rw [hden, div_neg]
      ring
    have hphi_lt : phiAux ((V + 27) / 4) < phiAux ((V + 54) / 4) :=
      phiAux_strictMono (by linarith)
    have hphi2_pos : 0 < phiAux ((V + 27) / 4) := phiAux_pos _
    have hb_neg : betaM_printed V < 0 := by rw [hb_eq]; nlinarith
    have hsum_pos : 0 < alphaM V + betaM_printed V := by rw [ha_eq, hb_eq]; nlinarith
    have hminf_gt : 1 < gatingInf (alphaM V) (betaM_printed V) := by
      unfold gatingInf
      rw [one_lt_div hsum_pos]
      linarith
    have hdrift : 0 < gatingRHS (alphaM V) (betaM_printed V) 1 := by
      unfold gatingRHS gatingInf gatingTau
      have hsimp : (alphaM V / (alphaM V + betaM_printed V) - 1) / (1 / (alphaM V + betaM_printed V)) =
          -betaM_printed V := by
        field_simp [ne_of_gt hsum_pos]
        ring
      rw [hsimp]
      linarith
    exact ⟨hb_neg, hsum_pos, hminf_gt, hdrift⟩
  · -- Part 5: Verbatim Erratum 3 (alpha_n_printed sign flip, negative tau_n & IVT singularity)
    have han_neg : ∀ V : ℝ, V < -54 → alphaN_printed V < 0 := by
      intro V hV
      unfold alphaN_printed
      have hden : 1 - Real.exp (-(V + 54) / 4) < 0 := by
        have h := Real.one_lt_exp_iff.mpr (show 0 < -(V + 54) / 4 by linarith)
        linarith
      exact div_neg_of_pos_of_neg (by positivity) hden
    have han_pos : ∀ V : ℝ, -54 < V → 0 < alphaN_printed V := by
      intro V hV
      unfold alphaN_printed
      have hden : 0 < 1 - Real.exp (-(V + 54) / 4) := by
        have h := Real.exp_lt_one_iff.mpr (show -(V + 54) / 4 < 0 by linarith)
        linarith
      exact div_pos (by positivity) hden
    -- At V = -55: alphaN_printed(-55) + betaN(-55) > 0 and n_inf(-55) < 0
    have hsum_m55 : 0 < alphaN_printed (-55) + betaN (-55) := by
      unfold alphaN_printed betaN
      have hden_ge : (1 : ℝ) / 4 ≤ Real.exp (-((-55 : ℝ) + 54) / 4) - 1 := by
        have h2 : (1 : ℝ) / 4 + 1 ≤ Real.exp (-((-55 : ℝ) + 54) / 4) := by
          have heq : -((-55 : ℝ) + 54) / 4 = 1 / 4 := by norm_num
          rw [heq]
          exact Real.add_one_le_exp ((1 : ℝ) / 4)
        linarith
      have hexp_m3 : Real.exp ((-55 : ℝ) + 52) ≤ (1 : ℝ) / 8 := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have he3 : (8 : ℝ) ≤ Real.exp 3 := by
          have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 3
          have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
          linarith
        have heq : (-55 : ℝ) + 52 = -3 := by norm_num
        rw [heq, Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos 3) (by norm_num)]
        linarith
      have hden_pos : 0 < Real.exp (-((-55 : ℝ) + 54) / 4) - 1 := by linarith
      have han_lb : -(16 : ℝ) / 1000 ≤
          ((32 : ℝ) / 1000) * Real.exp ((-55 : ℝ) + 52) /
            (1 - Real.exp (-((-55 : ℝ) + 54) / 4)) := by
        have hnegden : 1 - Real.exp (-((-55 : ℝ) + 54) / 4) =
            -(Real.exp (-((-55 : ℝ) + 54) / 4) - 1) := by ring
        rw [hnegden, div_neg]
        have hfrac : ((32 : ℝ) / 1000) * Real.exp ((-55 : ℝ) + 52) /
            (Real.exp (-((-55 : ℝ) + 54) / 4) - 1) ≤ (16 : ℝ) / 1000 := by
          rw [div_le_iff₀ hden_pos]
          nlinarith [hexp_m3, hden_ge]
        linarith
      have hbn_lb : (19 : ℝ) / 40 ≤ ((1 : ℝ) / 2) * Real.exp (-((-55 : ℝ) + 57) / 40) := by
        have heq : -((-55 : ℝ) + 57) / 40 = -(1 : ℝ) / 20 := by norm_num
        rw [heq]
        have h := Real.add_one_le_exp (-(1 : ℝ) / 20)
        linarith
      linarith
    have hninf_m55 : gatingInf (alphaN_printed (-55)) (betaN (-55)) < 0 := by
      unfold gatingInf
      exact div_neg_of_neg_of_pos (han_neg (-55) (by norm_num)) hsum_m55
    -- At V = -54 - 1/500: alphaN_printed(V) + betaN(V) < 0, tau_n < 0, n_inf > 1
    set Vb : ℝ := -54 - 1 / 500
    have hsum_Vb : alphaN_printed Vb + betaN Vb < 0 := by
      unfold alphaN_printed betaN
      have hbn_lt : ((1 : ℝ) / 2) * Real.exp (-(Vb + 57) / 40) < (1 : ℝ) / 2 := by
        have hlt : -(Vb + 57) / 40 < 0 := by dsimp only [Vb]; norm_num
        have he : Real.exp (-(Vb + 57) / 40) < 1 := Real.exp_lt_one_iff.mpr hlt
        linarith
      have hden_ub : Real.exp (-(Vb + 54) / 4) - 1 ≤ (1 : ℝ) / 1999 := by
        have heq : -(Vb + 54) / 4 = (1 : ℝ) / 2000 := by dsimp only [Vb]; norm_num
        rw [heq]
        have hle := exp_le_inv_one_sub (show (1 : ℝ) / 2000 < 1 by norm_num)
        have hnum : (1 - (1 : ℝ) / 2000)⁻¹ = (2000 : ℝ) / 1999 := by norm_num
        linarith
      have hden_pos : 0 < Real.exp (-(Vb + 54) / 4) - 1 := by
        have hgt : 0 < -(Vb + 54) / 4 := by dsimp only [Vb]; norm_num
        linarith [Real.one_lt_exp_iff.mpr hgt]
      have hnum_lb : (1 : ℝ) / 64 ≤ Real.exp (Vb + 52) := by
        have hehalf : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
          have h := exp_le_inv_one_sub (show (1 : ℝ) / 2 < 1 by norm_num)
          norm_num at h
          exact h
        have he3 : Real.exp 3 ≤ 64 := by
          have hpow : Real.exp 3 = (Real.exp ((1 : ℝ) / 2)) ^ 6 := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [hpow]
          have hle := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hehalf 6
          norm_num at hle
          exact hle
        have hem3 : (1 : ℝ) / 64 ≤ Real.exp (-3) := by
          rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by norm_num) (Real.exp_pos 3)]
          linarith
        have hmono : Real.exp (-3) ≤ Real.exp (Vb + 52) :=
          Real.exp_le_exp.mpr (by dsimp only [Vb]; norm_num)
        exact le_trans hem3 hmono
      have han_ub : ((32 : ℝ) / 1000) * Real.exp (Vb + 52) /
          (1 - Real.exp (-(Vb + 54) / 4)) ≤ -((1999 : ℝ) / 2000) := by
        have hnegden : 1 - Real.exp (-(Vb + 54) / 4) =
            -(Real.exp (-(Vb + 54) / 4) - 1) := by ring
        rw [hnegden, div_neg]
        have hfrac : (1999 : ℝ) / 2000 ≤
            ((32 : ℝ) / 1000) * Real.exp (Vb + 52) /
              (Real.exp (-(Vb + 54) / 4) - 1) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith [hnum_lb, hden_ub]
        linarith
      linarith
    have htau_Vb : gatingTau (alphaN_printed Vb) (betaN Vb) < 0 :=
      div_neg_of_pos_of_neg one_pos hsum_Vb
    have hninf_Vb : 1 < gatingInf (alphaN_printed Vb) (betaN Vb) := by
      unfold gatingInf
      have hbn_pos : 0 < betaN Vb := by unfold betaN; positivity
      rw [one_lt_div_of_neg hsum_Vb]
      linarith
    -- IVT on [-55, Vb] for f(V) = alphaN_printed V + betaN V
    have hcont : ContinuousOn (fun V : ℝ => alphaN_printed V + betaN V) (Set.Icc (-55) Vb) := by
      refine ContinuousOn.add ?_ ?_
      · unfold alphaN_printed
        refine ContinuousOn.div ?_ ?_ ?_
        · fun_prop
        · fun_prop
        · intro V hV
          have hlt : V < -54 := by dsimp only [Vb] at hV; linarith [hV.2]
          have he : 1 < Real.exp (-(V + 54) / 4) := Real.one_lt_exp_iff.mpr (by linarith)
          linarith
      · unfold betaN
        fun_prop
    have hivt : (0 : ℝ) ∈ (fun V : ℝ => alphaN_printed V + betaN V) '' Set.Icc (-55) Vb := by
      have hle : (-55 : ℝ) ≤ Vb := by dsimp only [Vb]; norm_num
      have hsub := intermediate_value_Icc' hle hcont
      exact hsub ⟨le_of_lt hsum_Vb, le_of_lt hsum_m55⟩
    rcases hivt with ⟨Vstar, ⟨hV1, hV2⟩, hVz⟩
    have hV1_lt : -55 < Vstar := by
      rcases lt_or_eq_of_le hV1 with h | h
      · exact h
      · subst h; linarith
    have hV2_lt : Vstar < Vb := by
      rcases lt_or_eq_of_le hV2 with h | h
      · exact h
      · subst h; linarith
    exact ⟨han_neg, han_pos, hsum_m55, hninf_m55, hsum_Vb, htau_Vb, hninf_Vb,
      ⟨Vstar, hV1_lt, hV2_lt, hVz⟩⟩

/-! ### Theorem 2: Goldman-Hodgkin-Katz L-Type Ca^{2+} Current & Verbatim Erratum 4 -/

/-- **Suite 2 (Eq. 8, line 113)**:
    1. Repaired GHK current `iCaL_repaired p V` has exact decomposition
       `PBarCa * zCa * F * (Ca_i * phi(lam V) - Ca_o * phi(-lam V))`, is continuous at `V = 0`
       with strictly inward value `PBarCa * zCa * F * (Ca_i - Ca_o) < 0`, is globally strictly
       increasing in `V`, vanishes uniquely at the positive Nernst potential `E_Ca > 0`, and
       satisfies the exact biophysical sign partition (`< 0` iff `V < E_Ca`, `> 0` iff `V > E_Ca`);
    2. **Verbatim Erratum 4 (Eq. 8, line 113)**: printed `iCaL_printed p V` has its unique nonzero
       zero at `-E_Ca < 0` (exact sign inversion of the Nernst potential), produces erroneous
       outward efflux `iCaL_printed p V > 0` for EVERY `V > 0` (including the entire physiological
       inward range `0 < V < E_Ca`), and suffers a non-removable first-order pole blowing up to
       `+infinity` as `V -> 0+` and `-infinity` as `V -> 0-`. -/
theorem solution_ghk_calcium_current_and_erratum4 (p : GHKCaParams) :
    (0 < ghkLambda p ∧ 0 < caNernstPot p) ∧
    (iCaL_repaired p 0 < 0 ∧
     Tendsto (iCaL_repaired p) (𝓝 0) (𝓝 (iCaL_repaired p 0)) ∧
     StrictMono (iCaL_repaired p) ∧
     iCaL_repaired p (caNernstPot p) = 0 ∧
     (∀ V : ℝ, iCaL_repaired p V = 0 ↔ V = caNernstPot p) ∧
     (∀ V : ℝ, iCaL_repaired p V < 0 ↔ V < caNernstPot p) ∧
     (∀ V : ℝ, 0 < iCaL_repaired p V ↔ caNernstPot p < V)) ∧
    ((∀ V : ℝ, V ≠ 0 → (iCaL_printed p V = 0 ↔ V = -caNernstPot p)) ∧
     (∀ V : ℝ, 0 < V → 0 < iCaL_printed p V) ∧
     (∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧
       (∀ V : ℝ, 0 < V → V < δ → M < iCaL_printed p V) ∧
       (∀ V : ℝ, -δ < V → V < 0 → iCaL_printed p V < -M))) := by
  have hlam : 0 < ghkLambda p := by
    unfold ghkLambda
    exact div_pos (mul_pos p.zCa_pos p.F_pos) (mul_pos p.R_pos p.T_pos)
  have hCa_o_pos : 0 < p.Ca_o := lt_trans p.Ca_i_pos p.Ca_i_lt_Ca_o
  have hnernst : 0 < caNernstPot p := by
    unfold caNernstPot
    have hgt : 1 < p.Ca_o / p.Ca_i := (one_lt_div p.Ca_i_pos).mpr p.Ca_i_lt_Ca_o
    exact mul_pos (one_div_pos.mpr hlam) (Real.log_pos hgt)
  have hpref : 0 < p.PBarCa * (p.zCa * p.F_const) :=
    mul_pos p.PBarCa_pos (mul_pos p.zCa_pos p.F_pos)
  -- Master representation of iCaL_repaired via phiAux
  have hrep : ∀ V : ℝ, iCaL_repaired p V =
      p.PBarCa * (p.zCa * p.F_const) *
        (p.Ca_i * phiAux (ghkLambda p * V) - p.Ca_o * phiAux (-(ghkLambda p * V))) := by
    intro V
    unfold iCaL_repaired
    by_cases hV : V = 0
    · subst hV
      simp [phiAux]
    · simp only [hV, ↓reduceIte]
      set x : ℝ := ghkLambda p * V
      have hx : x ≠ 0 := mul_ne_zero (ne_of_gt hlam) hV
      have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
      have hden1 : 1 - Real.exp (-x) ≠ 0 := by
        intro h
        exact hx (by linarith [exp_eq_one_imp (show Real.exp (-x) = 1 by linarith)])
      have hden2 : 1 - Real.exp x ≠ 0 := by
        intro h
        exact hx (exp_eq_one_imp (by linarith))
      have hphi1 : phiAux x = x / (1 - Real.exp (-x)) := by unfold phiAux; simp [hx]
      have hphi2 : phiAux (-x) = (-x) / (1 - Real.exp x) := by unfold phiAux; simp [hnx]
      rw [hphi1, hphi2]
      have hprod : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hRT : p.R_const * p.T_temp ≠ 0 := ne_of_gt (mul_pos p.R_pos p.T_pos)
      have hxdef : x = p.zCa * p.F_const / (p.R_const * p.T_temp) * V := by rfl
      have hnegx : -ghkLambda p * V = -x := by dsimp only [x]; ring
      rw [hnegx]
      have halg : p.Ca_i * (x / (1 - Real.exp (-x))) - p.Ca_o * (-x / (1 - Real.exp x)) =
          x * ((p.Ca_i - p.Ca_o * Real.exp (-x)) / (1 - Real.exp (-x))) := by
        field_simp [hden1, hden2]
        nlinarith [hprod]
      rw [halg, hxdef]
      field_simp [hRT, hden1]
  have hmono : StrictMono (iCaL_repaired p) := by
    intro V1 V2 hlt
    rw [hrep V1, hrep V2]
    have h1 : phiAux (ghkLambda p * V1) < phiAux (ghkLambda p * V2) :=
      phiAux_strictMono (mul_lt_mul_of_pos_left hlt hlam)
    have h2 : phiAux (-(ghkLambda p * V2)) < phiAux (-(ghkLambda p * V1)) :=
      phiAux_strictMono (by nlinarith)
    have hdiff : p.Ca_i * phiAux (ghkLambda p * V1) - p.Ca_o * phiAux (-(ghkLambda p * V1)) <
        p.Ca_i * phiAux (ghkLambda p * V2) - p.Ca_o * phiAux (-(ghkLambda p * V2)) := by
      nlinarith [p.Ca_i_pos, hCa_o_pos]
    exact mul_lt_mul_of_pos_left hdiff hpref
  have hzero_nernst : iCaL_repaired p (caNernstPot p) = 0 := by
    unfold iCaL_repaired
    simp only [ne_of_gt hnernst, ↓reduceIte]
    have hexp_eq : Real.exp (-ghkLambda p * caNernstPot p) = p.Ca_i / p.Ca_o := by
      unfold caNernstPot
      have harg : -ghkLambda p * ((1 / ghkLambda p) * Real.log (p.Ca_o / p.Ca_i)) =
          -Real.log (p.Ca_o / p.Ca_i) := by
        field_simp [ne_of_gt hlam]
      rw [harg, Real.exp_neg, Real.exp_log (div_pos hCa_o_pos p.Ca_i_pos), inv_div]
    rw [hexp_eq]
    have hnum : p.Ca_i - p.Ca_o * (p.Ca_i / p.Ca_o) = 0 := by
      field_simp [ne_of_gt hCa_o_pos]
      ring
    rw [hnum, zero_div, mul_zero]
  have hcont0 : Tendsto (iCaL_repaired p) (𝓝 0) (𝓝 (iCaL_repaired p 0)) := by
    have hfun : iCaL_repaired p = fun V =>
        p.PBarCa * (p.zCa * p.F_const) *
          (p.Ca_i * phiAux (ghkLambda p * V) - p.Ca_o * phiAux (-(ghkLambda p * V))) :=
      funext hrep
    rw [hfun]
    have ht1 : Tendsto (fun V : ℝ => ghkLambda p * V) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun V : ℝ => ghkLambda p * V) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    have ht2 : Tendsto (fun V : ℝ => -(ghkLambda p * V)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun V : ℝ => -(ghkLambda p * V)) :=
        (continuous_const.mul continuous_id).neg
      simpa using hc.tendsto 0
    have hp1 : Tendsto (fun V : ℝ => phiAux (ghkLambda p * V)) (𝓝 0) (𝓝 1) :=
      phiAux_tendsto_zero.comp ht1
    have hp2 : Tendsto (fun V : ℝ => phiAux (-(ghkLambda p * V))) (𝓝 0) (𝓝 1) :=
      phiAux_tendsto_zero.comp ht2
    simpa [phiAux] using ((hp1.const_mul p.Ca_i).sub (hp2.const_mul p.Ca_o)).const_mul
      (p.PBarCa * (p.zCa * p.F_const))
  refine ⟨⟨hlam, hnernst⟩, ⟨?_, hcont0, hmono, hzero_nernst, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · unfold iCaL_repaired
    simp only [↓reduceIte]
    exact mul_neg_of_pos_of_neg hpref (by linarith [p.Ca_i_lt_Ca_o])
  · intro V
    constructor
    · intro h
      exact hmono.injective (h.trans hzero_nernst.symm)
    · intro h; rw [h]; exact hzero_nernst
  · intro V
    rw [← hzero_nernst]
    exact hmono.lt_iff_lt
  · intro V
    rw [← hzero_nernst]
    exact hmono.lt_iff_lt
  · -- Erratum 4a: unique nonzero zero of printed Eq. (8) is -E_Ca
    intro V hV
    unfold iCaL_printed
    have hC : 0 < p.PBarCa * ((p.zCa * p.F_const) ^ 2 / (p.R_const * p.T_temp)) := by
      exact mul_pos p.PBarCa_pos (div_pos (sq_pos_of_pos (mul_pos p.zCa_pos p.F_pos))
        (mul_pos p.R_pos p.T_pos))
    have hden : 1 - Real.exp (-ghkLambda p * V) ≠ 0 := by
      intro h
      have h0 := exp_eq_one_imp (show Real.exp (-ghkLambda p * V) = 1 by linarith)
      have hprod : ghkLambda p * V = 0 := by linarith
      exact hV ((mul_eq_zero.mp hprod).resolve_left (ne_of_gt hlam))
    constructor
    · intro h
      have hfrac : (p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V)) /
          (1 - Real.exp (-ghkLambda p * V)) = 0 :=
        (mul_eq_zero.mp h).resolve_left (ne_of_gt hC)
      have hnum : p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V) = 0 :=
        (div_eq_zero_iff.mp hfrac).resolve_right hden
      have hexp : Real.exp (-ghkLambda p * V) = p.Ca_o / p.Ca_i := by
        have hmul : p.Ca_i * Real.exp (-ghkLambda p * V) = p.Ca_o := by linarith
        exact (eq_div_iff (ne_of_gt p.Ca_i_pos)).mpr (by linarith)
      have hlog : -ghkLambda p * V = Real.log (p.Ca_o / p.Ca_i) := by
        rw [← hexp, Real.log_exp]
      unfold caNernstPot
      field_simp [ne_of_gt hlam]
      linarith
    · intro h
      rw [h]
      have harg : -ghkLambda p * -caNernstPot p = Real.log (p.Ca_o / p.Ca_i) := by
        unfold caNernstPot
        field_simp [ne_of_gt hlam]
      rw [harg, Real.exp_log (div_pos hCa_o_pos p.Ca_i_pos)]
      have hnum : p.Ca_o - p.Ca_i * (p.Ca_o / p.Ca_i) = 0 := by
        field_simp [ne_of_gt p.Ca_i_pos]
        ring
      rw [hnum, zero_div, mul_zero]
  · -- Erratum 4b: printed Eq. (8) is strictly positive (outward!) for ALL V > 0
    intro V hV
    unfold iCaL_printed
    have hC : 0 < p.PBarCa * ((p.zCa * p.F_const) ^ 2 / (p.R_const * p.T_temp)) :=
      mul_pos p.PBarCa_pos (div_pos (sq_pos_of_pos (mul_pos p.zCa_pos p.F_pos))
        (mul_pos p.R_pos p.T_pos))
    have hexp : Real.exp (-ghkLambda p * V) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hnum : 0 < p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V) := by
      nlinarith [p.Ca_i_pos, p.Ca_i_lt_Ca_o]
    exact mul_pos hC (div_pos hnum (by linarith))
  · -- Erratum 4c: non-removable first-order pole at V = 0 blowing up to +inf / -inf
    intro M hM
    set C : ℝ := p.PBarCa * ((p.zCa * p.F_const) ^ 2 / (p.R_const * p.T_temp))
    have hC : 0 < C := mul_pos p.PBarCa_pos (div_pos (sq_pos_of_pos (mul_pos p.zCa_pos p.F_pos))
      (mul_pos p.R_pos p.T_pos))
    set gap : ℝ := p.Ca_o - p.Ca_i
    have hgap : 0 < gap := by dsimp only [gap]; linarith [p.Ca_i_lt_Ca_o]
    set δ1 : ℝ := 1 / (2 * ghkLambda p)
    set δ2 : ℝ := gap / (4 * p.Ca_i * ghkLambda p)
    set δ3 : ℝ := C * gap / (8 * ghkLambda p * M)
    set δ : ℝ := min δ1 (min δ2 δ3)
    have hδ1 : 0 < δ1 := div_pos one_pos (mul_pos two_pos hlam)
    have hδ2 : 0 < δ2 := div_pos hgap (mul_pos (mul_pos (by norm_num) p.Ca_i_pos) hlam)
    have hδ3 : 0 < δ3 := div_pos (mul_pos hC hgap) (mul_pos (mul_pos (by norm_num) hlam) hM)
    have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro V hV0 hVδ
      have hV3 : V < δ3 := lt_of_lt_of_le hVδ (le_trans (min_le_right _ _) (min_le_right _ _))
      have hx_pos : 0 < ghkLambda p * V := mul_pos hlam hV0
      have hden_pos : 0 < 1 - Real.exp (-ghkLambda p * V) := by
        linarith [Real.exp_lt_one_iff.mpr (show -ghkLambda p * V < 0 by linarith)]
      have hden_le : 1 - Real.exp (-ghkLambda p * V) ≤ ghkLambda p * V := by
        linarith [Real.add_one_le_exp (-ghkLambda p * V)]
      have hexp_lt : Real.exp (-ghkLambda p * V) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hnum_gt : gap < p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V) := by
        dsimp only [gap]; nlinarith [p.Ca_i_pos]
      unfold iCaL_printed
      change M < C * ((p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V)) /
        (1 - Real.exp (-ghkLambda p * V)))
      have hfrac_gt : gap / (ghkLambda p * V) <
          (p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V)) /
            (1 - Real.exp (-ghkLambda p * V)) := by
        rw [div_lt_div_iff₀ hx_pos hden_pos]
        nlinarith [hnum_gt, hden_le]
      have hM_lt : M < C * (gap / (ghkLambda p * V)) := by
        have hV3' : ghkLambda p * V < C * gap / (8 * M) := by
          dsimp only [δ3] at hV3
          have hmul := mul_lt_mul_of_pos_left hV3 hlam
          have hsimp : ghkLambda p * (C * gap / (8 * ghkLambda p * M)) = C * gap / (8 * M) := by
            field_simp [ne_of_gt hlam, ne_of_gt hM]
          linarith
        rw [mul_div_assoc', lt_div_iff₀ hx_pos]
        have hmul8 : 8 * M * (ghkLambda p * V) < C * gap := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 8 * M by positivity)).mp hV3'
          linarith
        nlinarith [hM, hx_pos]
      nlinarith [hC, hfrac_gt, hM_lt]
    · intro V hVδ hV0
      have hneg : -V < δ := by linarith
      have hV1 : -V < δ1 := lt_of_lt_of_le hneg (min_le_left _ _)
      have hV2 : -V < δ2 :=
        lt_of_lt_of_le hneg (le_trans (min_le_right _ _) (min_le_left _ _))
      have hV3 : -V < δ3 :=
        lt_of_lt_of_le hneg (le_trans (min_le_right _ _) (min_le_right _ _))
      set u : ℝ := ghkLambda p * (-V)
      have hu_pos : 0 < u := mul_pos hlam (by linarith)
      have hu_half : u < 1 / 2 := by
        dsimp only [u, δ1] at hV1 ⊢
        have := mul_lt_mul_of_pos_left hV1 hlam
        have hsimp : ghkLambda p * (1 / (2 * ghkLambda p)) = 1 / 2 := by
          field_simp [ne_of_gt hlam]
        linarith
      have hexp_le : Real.exp u ≤ 1 + 2 * u := by
        have h1 := exp_le_inv_one_sub (show u < 1 by linarith)
        have h2 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
          rw [← one_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hden_pos : 0 < Real.exp u - 1 := by linarith [Real.one_lt_exp_iff.mpr hu_pos]
      have hden_le : Real.exp u - 1 ≤ 2 * u := by linarith
      have hnum_gt : gap / 2 < p.Ca_o - p.Ca_i * Real.exp u := by
        have hu2 : 2 * p.Ca_i * u < gap / 2 := by
          dsimp only [u, δ2] at hV2 ⊢
          have hmul := mul_lt_mul_of_pos_left hV2
            (mul_pos (mul_pos two_pos p.Ca_i_pos) hlam)
          have hsimp : 2 * p.Ca_i * ghkLambda p * (gap / (4 * p.Ca_i * ghkLambda p)) = gap / 2 := by
            field_simp [ne_of_gt p.Ca_i_pos, ne_of_gt hlam]
            ring
          linarith
        dsimp only [gap] at hu2 ⊢
        nlinarith [p.Ca_i_pos, hexp_le]
      unfold iCaL_printed
      change C * ((p.Ca_o - p.Ca_i * Real.exp (-ghkLambda p * V)) /
        (1 - Real.exp (-ghkLambda p * V))) < -M
      have harg : -ghkLambda p * V = u := by dsimp only [u]; ring
      rw [harg]
      have hnegden : 1 - Real.exp u = -(Real.exp u - 1) := by ring
      rw [hnegden, div_neg]
      have hfrac_gt : (gap / 2) / (2 * u) < (p.Ca_o - p.Ca_i * Real.exp u) / (Real.exp u - 1) := by
        rw [div_lt_div_iff₀ (by linarith) hden_pos]
        nlinarith [hnum_gt, hden_le]
      have hM_lt : M < C * ((gap / 2) / (2 * u)) := by
        have hu3 : u < C * gap / (8 * M) := by
          dsimp only [u, δ3] at hV3 ⊢
          have hmul := mul_lt_mul_of_pos_left hV3 hlam
          have hsimp : ghkLambda p * (C * gap / (8 * ghkLambda p * M)) = C * gap / (8 * M) := by
            field_simp [ne_of_gt hlam, ne_of_gt hM]
          linarith
        have hmul8 : 8 * M * u < C * gap := by
          have := (lt_div_iff₀ (show (0 : ℝ) < 8 * M by positivity)).mp hu3
          linarith
        have hsimp2 : C * ((gap / 2) / (2 * u)) = C * gap / (4 * u) := by
          field_simp [ne_of_gt hu_pos]
          ring
        rw [hsimp2, lt_div_iff₀ (by linarith)]
        nlinarith [hM, hu_pos]
      nlinarith [hC, hfrac_gt, hM_lt]

/-! ### Theorem 3: Synaptic Bounds, HH Voltage Trapping, Lyapunov Dissipation & Errata 1b, 5a -/

/-- **Suite 3 (Eqs. 1-5, 9-10 & Table 1 line 185)**:
    1. Synaptic conductance bounds `0 <= g_syn * sum s_k <= k * g_syn` and excitatory/inhibitory
       directionality & monotonicity (Eq. 10);
    2. Global HH membrane voltage trapping box `[V_low, V_high]` and exact excess-voltage
       quadratic Lyapunov dissipation `cm * (V - E_bdry) * dV/dt <= -(g_L/cm) W(V) + I_app^2/(2 g_L)`
       independent of arbitrarily large channel conductances `g_Na, g_K, g_syn` (Eqs. 1-5, 9);
    3. Exact zero-sum conservation `sum_i I_{gap,i} = 0` and synchronization Lyapunov dissipation
       `-sum_i V_i I_{gap,i} = -(1/2) sum_{i,j} g_{ij} (V_i - V_j)^2 <= 0` for symmetric FSI gap
       junctions (Eq. 9);
    4. **Verbatim Erratum 1b (Table 1, line 185)**: printed `E_M = 0 mV` inverts the M-current
       driving force for every subthreshold `V in (-100, 0) mV`, shifting `I_M` by `-200 M uA/cm^2`
       (e.g., `-134 uA/cm^2` depolarizing vs `+66 uA/cm^2` hyperpolarizing at `V = -67 mV, M = 1`);
    5. **Verbatim Erratum 5a (Eq. 2, line 87)**: exact discrepancy `(I_{Ge->Sn} - I_{Gi->Sn}) / c_m`
       between printed `-I_{Gi->Sn}` and anatomically correct `-I_{Ge->Sn}` in STN membrane ODE. -/
theorem solution_synaptic_conductance_voltage_trapping_lyapunov_and_erratum1b_5a :
    (∀ (k : ℕ) (gSyn V_post V_rev : ℝ) (s : Fin k → ℝ),
      0 ≤ gSyn → (∀ i, 0 ≤ s i ∧ s i ≤ 1) →
      0 ≤ gSyn * (∑ i : Fin k, s i) ∧
      gSyn * (∑ i : Fin k, s i) ≤ (k : ℝ) * gSyn ∧
      (V_rev ≤ V_post → -synCurrent gSyn V_post V_rev s ≤ 0) ∧
      (V_post ≤ V_rev → 0 ≤ -synCurrent gSyn V_post V_rev s)) ∧
    (∀ (m : ℕ) (cm gL E_L E_min E_max I_app : ℝ) (gCh ECh : Fin m → ℝ),
      0 < cm → 0 < gL → E_min ≤ E_L → E_L ≤ E_max →
      (∀ j, 0 ≤ gCh j ∧ E_min ≤ ECh j ∧ ECh j ≤ E_max) →
      let V_high := E_max + max 0 (I_app / gL)
      let V_low := E_min + min 0 (I_app / gL)
      (∀ V : ℝ, V_high ≤ V → hhMembraneRHS cm gL E_L I_app gCh ECh V ≤ -(gL / cm) * (V - V_high)) ∧
      (∀ V : ℝ, V ≤ V_low → -(gL / cm) * (V - V_low) ≤ hhMembraneRHS cm gL E_L I_app gCh ECh V) ∧
      (∀ V : ℝ, E_max ≤ V →
        cm * (V - E_max) * hhMembraneRHS cm gL E_L I_app gCh ECh V ≤
          -(gL / cm) * excessLyapunov cm E_min E_max V + I_app ^ 2 / (2 * gL)) ∧
      (∀ V : ℝ, V ≤ E_min →
        cm * (V - E_min) * hhMembraneRHS cm gL E_L I_app gCh ECh V ≤
          -(gL / cm) * excessLyapunov cm E_min E_max V + I_app ^ 2 / (2 * gL))) ∧
    (∀ (N : ℕ) (gGap : Fin N → Fin N → ℝ) (V : Fin N → ℝ),
      (∀ i j, gGap i j = gGap j i) → (∀ i j, 0 ≤ gGap i j) →
      (∑ i : Fin N, fsiGapCurrent gGap V i = 0) ∧
      (-∑ i : Fin N, V i * fsiGapCurrent gGap V i =
        -((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) ^ 2) ∧
      (-∑ i : Fin N, V i * fsiGapCurrent gGap V i ≤ 0)) ∧
    ((∀ V M : ℝ, -100 < V → V < 0 → 0 < M →
      iM_current witnessTable1MSN.g_M M V witnessTable1MSN.E_M_printed < 0 ∧
      0 < iM_current witnessTable1MSN.g_M M V witnessTable1MSN.E_M_repaired ∧
      iM_current witnessTable1MSN.g_M M V witnessTable1MSN.E_M_repaired -
        iM_current witnessTable1MSN.g_M M V witnessTable1MSN.E_M_printed = 200 * M) ∧
     iM_current witnessTable1MSN.g_M 1 (-67) witnessTable1MSN.E_M_printed = -134 ∧
     iM_current witnessTable1MSN.g_M 1 (-67) witnessTable1MSN.E_M_repaired = 66) ∧
    (∀ cm I_ion I_Gi_Sn I_Ge_Sn I_Snapp : ℝ, cm ≠ 0 →
      stnRHS_printed cm I_ion I_Gi_Sn I_Snapp - stnRHS_repaired cm I_ion I_Ge_Sn I_Snapp =
        (I_Ge_Sn - I_Gi_Sn) / cm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Synaptic conductance bounds and sign directionality
    intro k gSyn V_post V_rev s hg hs
    have hsum0 : 0 ≤ ∑ i : Fin k, s i :=
      Finset.sum_nonneg (fun i _ => (hs i).1)
    have hsumk : ∑ i : Fin k, s i ≤ (k : ℝ) := by
      calc
        ∑ i : Fin k, s i ≤ ∑ _i : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hs i).2)
        _ = (k : ℝ) := by simp
    refine ⟨mul_nonneg hg hsum0, ?_, ?_, ?_⟩
    · calc
        gSyn * ∑ i : Fin k, s i ≤ gSyn * (k : ℝ) := mul_le_mul_of_nonneg_left hsumk hg
        _ = (k : ℝ) * gSyn := mul_comm _ _
    · intro hle
      unfold synCurrent
      have h0 : 0 ≤ gSyn * (V_post - V_rev) * ∑ i : Fin k, s i :=
        mul_nonneg (mul_nonneg hg (by linarith)) hsum0
      linarith
    · intro hle
      unfold synCurrent
      have h0 : gSyn * (V_post - V_rev) * ∑ i : Fin k, s i ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hg (by linarith)) hsum0
      linarith
  · -- Part 2: HH membrane voltage trapping box & excess-voltage Lyapunov dissipation
    intro m cm gL E_L E_min E_max I_app gCh ECh hcm hgL hEL1 hEL2 hch V_high V_low
    have hsum_nonneg_hi : ∀ V : ℝ, E_max ≤ V → 0 ≤ ∑ j : Fin m, gCh j * (V - ECh j) := by
      intro V hV
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hch j).1 (by linarith [(hch j).2.2]))
    have hsum_nonpos_lo : ∀ V : ℝ, V ≤ E_min → ∑ j : Fin m, gCh j * (V - ECh j) ≤ 0 := by
      intro V hV
      exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hch j).1 (by linarith [(hch j).2.1]))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V hV
      have hVE : E_max ≤ V := by
        dsimp only [V_high] at hV
        linarith [le_max_left (0 : ℝ) (I_app / gL)]
      have hsum := hsum_nonneg_hi V hVE
      have hI : I_app ≤ gL * max 0 (I_app / gL) := by
        have h1 : I_app / gL ≤ max 0 (I_app / gL) := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hgL)
        rwa [mul_div_cancel₀ _ (ne_of_gt hgL)] at h2
      unfold hhMembraneRHS
      have hnum : -gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app ≤
          -gL * (V - V_high) := by
        dsimp only [V_high]
        nlinarith [hgL, hEL2, hsum, hI]
      have hmul := mul_le_mul_of_nonneg_left hnum (one_div_nonneg.mpr (le_of_lt hcm))
      have hrew : (1 / cm) * (-gL * (V - V_high)) = -(gL / cm) * (V - V_high) := by ring
      linarith
    · intro V hV
      have hVE : V ≤ E_min := by
        dsimp only [V_low] at hV
        linarith [min_le_left (0 : ℝ) (I_app / gL)]
      have hsum := hsum_nonpos_lo V hVE
      have hI : gL * min 0 (I_app / gL) ≤ I_app := by
        have h1 : min 0 (I_app / gL) ≤ I_app / gL := min_le_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hgL)
        rwa [mul_div_cancel₀ _ (ne_of_gt hgL)] at h2
      unfold hhMembraneRHS
      have hnum : -gL * (V - V_low) ≤
          -gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app := by
        dsimp only [V_low]
        nlinarith [hgL, hEL1, hsum, hI]
      have hmul := mul_le_mul_of_nonneg_left hnum (one_div_nonneg.mpr (le_of_lt hcm))
      have hrew : (1 / cm) * (-gL * (V - V_low)) = -(gL / cm) * (V - V_low) := by ring
      linarith
    · intro V hV
      have hsum := hsum_nonneg_hi V hV
      unfold hhMembraneRHS excessLyapunov
      have hEmin_le : E_min ≤ E_max := le_trans hEL1 hEL2
      have hmax1 : max 0 (V - E_max) = V - E_max := max_eq_right (by linarith)
      have hmax2 : max 0 (E_min - V) = 0 := max_eq_left (by linarith)
      rw [hmax1, hmax2]
      have hcancel : cm * (V - E_max) *
          ((1 / cm) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app)) =
          (V - E_max) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app) := by
        field_simp [ne_of_gt hcm]
      rw [hcancel]
      have hlyap : -(gL / cm) * (cm / 2 * ((V - E_max) ^ 2 + 0 ^ 2)) + I_app ^ 2 / (2 * gL) =
          -(gL / 2) * (V - E_max) ^ 2 + I_app ^ 2 / (2 * gL) := by
        field_simp [ne_of_gt hcm]
        ring
      rw [hlyap]
      have hsq : 0 ≤ (gL * (V - E_max) - I_app) ^ 2 := sq_nonneg _
      have hyoung : (V - E_max) * I_app ≤ (gL / 2) * (V - E_max) ^ 2 + I_app ^ 2 / (2 * gL) := by
        have hdiv : 0 ≤ (gL * (V - E_max) - I_app) ^ 2 / (2 * gL) :=
          div_nonneg hsq (by positivity)
        have hexp : (gL * (V - E_max) - I_app) ^ 2 / (2 * gL) =
            (gL / 2) * (V - E_max) ^ 2 - (V - E_max) * I_app + I_app ^ 2 / (2 * gL) := by
          field_simp [ne_of_gt hgL]
          ring
        linarith
      have hch_prod : 0 ≤ (V - E_max) * ∑ j : Fin m, gCh j * (V - ECh j) :=
        mul_nonneg (by linarith) hsum
      have hleak : gL * (V - E_max) ^ 2 ≤ gL * (V - E_max) * (V - E_L) := by
        have h1 : 0 ≤ gL * (V - E_max) := mul_nonneg (le_of_lt hgL) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left (show V - E_max ≤ V - E_L by linarith) h1
        nlinarith
      have hexpand : (V - E_max) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app) =
          -gL * (V - E_max) * (V - E_L) - (V - E_max) * ∑ j : Fin m, gCh j * (V - ECh j) +
            (V - E_max) * I_app := by ring
      linarith
    · intro V hV
      have hsum := hsum_nonpos_lo V hV
      unfold hhMembraneRHS excessLyapunov
      have hEmin_le : E_min ≤ E_max := le_trans hEL1 hEL2
      have hmax1 : max 0 (V - E_max) = 0 := max_eq_left (by linarith)
      have hmax2 : max 0 (E_min - V) = E_min - V := max_eq_right (by linarith)
      rw [hmax1, hmax2]
      have hcancel : cm * (V - E_min) *
          ((1 / cm) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app)) =
          (V - E_min) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app) := by
        field_simp [ne_of_gt hcm]
      rw [hcancel]
      have hlyap : -(gL / cm) * (cm / 2 * (0 ^ 2 + (E_min - V) ^ 2)) + I_app ^ 2 / (2 * gL) =
          -(gL / 2) * (E_min - V) ^ 2 + I_app ^ 2 / (2 * gL) := by
        field_simp [ne_of_gt hcm]
        ring
      rw [hlyap]
      have hsq : 0 ≤ (gL * (E_min - V) + I_app) ^ 2 := sq_nonneg _
      have hyoung : (V - E_min) * I_app ≤ (gL / 2) * (E_min - V) ^ 2 + I_app ^ 2 / (2 * gL) := by
        have hdiv : 0 ≤ (gL * (E_min - V) + I_app) ^ 2 / (2 * gL) :=
          div_nonneg hsq (by positivity)
        have hexp : (gL * (E_min - V) + I_app) ^ 2 / (2 * gL) =
            (gL / 2) * (E_min - V) ^ 2 - (V - E_min) * I_app + I_app ^ 2 / (2 * gL) := by
          field_simp [ne_of_gt hgL]
          ring
        linarith
      have hch_prod : 0 ≤ (V - E_min) * ∑ j : Fin m, gCh j * (V - ECh j) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) hsum
      have hleak : gL * (E_min - V) ^ 2 ≤ gL * (V - E_min) * (V - E_L) := by
        have h1 : 0 ≤ gL * (E_min - V) := mul_nonneg (le_of_lt hgL) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left (show E_min - V ≤ E_L - V by linarith) h1
        nlinarith
      have hexpand : (V - E_min) * (-gL * (V - E_L) - ∑ j : Fin m, gCh j * (V - ECh j) + I_app) =
          -gL * (V - E_min) * (V - E_L) - (V - E_min) * ∑ j : Fin m, gCh j * (V - ECh j) +
            (V - E_min) * I_app := by ring
      linarith
  · -- Part 3: FSI gap-junction conservation & synchronization dissipation
    intro N gGap V hsym hnonneg
    have hcons : ∑ i : Fin N, fsiGapCurrent gGap V i = 0 := by
      unfold fsiGapCurrent
      have hswap : ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) =
          -(∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j)) := by
        calc
          ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j)
              = ∑ j : Fin N, ∑ i : Fin N, gGap i j * (V i - V j) := Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, gGap j i * (V j - V i) := rfl
          _ = ∑ i : Fin N, ∑ j : Fin N, -(gGap i j * (V i - V j)) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hsym j i]; ring
          _ = -(∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j)) := by
                simp [Finset.sum_neg_distrib]
      linarith
    have hdiss : ∑ i : Fin N, V i * fsiGapCurrent gGap V i =
        ((1 : ℝ) / 2) * ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) ^ 2 := by
      unfold fsiGapCurrent
      have hS1 : ∑ i : Fin N, V i * ∑ j : Fin N, gGap i j * (V i - V j) =
          ∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hS2 : ∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j) =
          ∑ i : Fin N, ∑ j : Fin N, gGap i j * (-V j) * (V i - V j) := by
        calc
          ∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j)
              = ∑ j : Fin N, ∑ i : Fin N, gGap i j * V i * (V i - V j) := Finset.sum_comm
          _ = ∑ i : Fin N, ∑ j : Fin N, gGap j i * V j * (V j - V i) := rfl
          _ = ∑ i : Fin N, ∑ j : Fin N, gGap i j * (-V j) * (V i - V j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hsym j i]; ring
      have hdouble : 2 * (∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j)) =
          ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) ^ 2 := by
        calc
          2 * (∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j))
              = (∑ i : Fin N, ∑ j : Fin N, gGap i j * V i * (V i - V j)) +
                (∑ i : Fin N, ∑ j : Fin N, gGap i j * (-V j) * (V i - V j)) := by linarith [hS2]
          _ = ∑ i : Fin N, ∑ j : Fin N,
                (gGap i j * V i * (V i - V j) + gGap i j * (-V j) * (V i - V j)) := by
                simp only [← Finset.sum_add_distrib]
          _ = ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hS1]
      linarith
    have hnonpos : -∑ i : Fin N, V i * fsiGapCurrent gGap V i ≤ 0 := by
      rw [hdiss]
      have hsq : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, gGap i j * (V i - V j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (hnonneg i j) (sq_nonneg _)
      linarith
    exact ⟨hcons, by rw [hdiss]; ring, hnonpos⟩
  · -- Part 4: Verbatim Erratum 1b (E_M = 0 mV driving-force sign inversion)
    refine ⟨?_, ?_, ?_⟩
    · intro V M hV1 hV2 hM
      unfold iM_current witnessTable1MSN
      refine ⟨by nlinarith, by nlinarith, by ring⟩
    · unfold iM_current witnessTable1MSN; norm_num
    · unfold iM_current witnessTable1MSN; norm_num
  · -- Part 5: Verbatim Erratum 5a (Eq. 2 wiring error I_{Gi->Sn} vs I_{Ge->Sn})
    intro cm I_ion I_Gi_Sn I_Ge_Sn I_Snapp hcm
    unfold stnRHS_printed stnRHS_repaired
    field_simp [hcm]
    ring

/-! ### Theorem 4: Wilson-Cowan Sigmoid, Sharp Global Absorbing Box, DCN Stability & Errata 5b-d -/

/-- **Suite 4 (Eqs. 11-18, 21 & Table 2)**:
    1. Exact shifted Wilson-Cowan sigmoid properties (`H(0) = 0`, `0 < H'(x) <= b/4` with peak
       `H'(theta) = b/4`, range `(-c, 1 - c)`) and **Verbatim Erratum 5c**: `H(x) < 0` for every
       `x < 0` (refuting line 166's nonnegative firing fraction claim) and `wcPopRHS(0, x) < 0`
       for all `x < 0` (proving `[0, k]` is NOT positively invariant);
    2. Exact sharp global absorbing & positively invariant box `[U_-, U_+]` (`U_- = -k exp(-b theta) < 0`,
       `U_+ = k exp(b theta) / (2 exp(b theta) + 1) < k / 2`): for ALL `x : R`, `wcPopRHS > 0` for
       every `U <= U_-` and `wcPopRHS < 0` for every `U >= U_+` (including `U > k`);
    3. Exact closed-form exponential solution of uncoupled cerebellar DCN Eq. (14) converging
       globally to `E_Dn^* in (0, U_+)` with rate `(1 + H_e(ext)) / tau_Dn > 1 / tau_Dn`;
    4. **Verbatim Erratum 5b (Eq. 13, line 146)**: `H_e` vs `H_i` mismatch on `I_Rt` flips bias
       sign across cortical activity (`H_i(2) < H_e(2)` at Healthy `w_6 E_Cx ~ 2`, whereas
       `H_e(3.7) < H_i(3.7)` at `x = theta_i = 3.7`);
    5. **Verbatim Erratum 5d (Eq. 21, line 215)**: replacing `E_Sn > 0` by subthreshold `V_Sn < 0`
       inverts `w_9 V_Sn < 0 < w_9 E_Sn` and flips `H_i(w_9 V_Sn) < 0 < H_i(w_9 E_Sn)`. -/
theorem solution_wilson_cowan_sigmoid_trapping_dcn_equilibrium_and_erratum5bcd :
    (∀ b θ : ℝ, 0 < b →
      wcSigmoid b θ 0 = 0 ∧
      StrictMono (wcSigmoid b θ) ∧
      wcSigmoidDeriv b θ θ = b / 4 ∧
      (∀ x : ℝ, HasDerivAt (wcSigmoid b θ) (wcSigmoidDeriv b θ x) x ∧
        0 < wcSigmoidDeriv b θ x ∧ wcSigmoidDeriv b θ x ≤ b / 4 ∧
        -wcShift b θ < wcSigmoid b θ x ∧ wcSigmoid b θ x < 1 - wcShift b θ) ∧
      (∀ x : ℝ, x < 0 → wcSigmoid b θ x < 0) ∧
      (∀ τ k x : ℝ, 0 < τ → 0 < k → x < 0 → wcPopRHS τ k b θ 0 x < 0)) ∧
    (∀ τ k b θ : ℝ, 0 < τ → 0 < k → 0 < b →
      wcTrapLower k b θ < 0 ∧
      0 < wcTrapUpper k b θ ∧
      wcTrapUpper k b θ < k / 2 ∧
      (∀ U x : ℝ, U ≤ wcTrapLower k b θ → 0 < wcPopRHS τ k b θ U x) ∧
      (∀ U x : ℝ, wcTrapUpper k b θ ≤ U → wcPopRHS τ k b θ U x < 0)) ∧
    (∀ τ k b θ ext E0 : ℝ, 0 < τ → 0 < k → 0 < b → 0 < ext →
      0 < dcnEq k b θ ext ∧
      dcnEq k b θ ext < wcTrapUpper k b θ ∧
      1 / τ < dcnRate τ b θ ext ∧
      dcnSol τ k b θ ext E0 0 = E0 ∧
      (∀ t : ℝ, HasDerivAt (dcnSol τ k b θ ext E0)
        (wcPopRHS τ k b θ (dcnSol τ k b θ ext E0 t) ext) t) ∧
      Tendsto (dcnSol τ k b θ ext E0) atTop (𝓝 (dcnEq k b θ ext))) ∧
    (wcSigmoid witnessTable2Healthy.bi witnessTable2Healthy.θi 2 <
       wcSigmoid witnessTable2Healthy.be witnessTable2Healthy.θe 2 ∧
     wcSigmoid witnessTable2Healthy.be witnessTable2Healthy.θe ((37 : ℝ) / 10) <
       wcSigmoid witnessTable2Healthy.bi witnessTable2Healthy.θi ((37 : ℝ) / 10)) ∧
    (∀ V_Sn E_Sn : ℝ, V_Sn < 0 → 0 < E_Sn →
      wcSigmoid witnessTable2Parkinsonian.bi witnessTable2Parkinsonian.θi
        (witnessTable2Parkinsonian.w9 * V_Sn) < 0 ∧
      0 < wcSigmoid witnessTable2Parkinsonian.bi witnessTable2Parkinsonian.θi
        (witnessTable2Parkinsonian.w9 * E_Sn)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Wilson-Cowan shifted sigmoid & Erratum 5c
    intro b θ hb
    have h0 : wcSigmoid b θ 0 = 0 := by
      unfold wcSigmoid wcShift
      have hneg : -b * ((0 : ℝ) - θ) = b * θ := by ring
      rw [hneg, sub_self]
    have hmono := wcSigmoid_strictMono hb θ
    refine ⟨h0, hmono, ?_, ?_, ?_, ?_⟩
    · unfold wcSigmoidDeriv; norm_num
    · intro x
      have hbds := wcSigmoid_bounds b θ x
      have hd := wcSigmoidDeriv_bounds hb θ x
      exact ⟨wcSigmoid_hasDerivAt b θ x, hd.1, hd.2, hbds.1, hbds.2⟩
    · intro x hx
      rw [← h0]
      exact hmono hx
    · intro τ k x hτ hk hx
      unfold wcPopRHS
      have hneg : wcSigmoid b θ x < 0 := by rw [← h0]; exact hmono hx
      have hprod : -0 + (k - 0) * wcSigmoid b θ x < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg (one_div_pos.mpr hτ) hprod
  · -- Part 2: Exact sharp global absorbing box [U_-, U_+]
    intro τ k b θ hτ hk _hb
    set E : ℝ := Real.exp (b * θ)
    have hE : 0 < E := Real.exp_pos _
    have hc_eq : wcShift b θ = 1 / (1 + E) := rfl
    have hlo_neg : wcTrapLower k b θ < 0 := by
      unfold wcTrapLower
      exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _)
    have hhi_pos : 0 < wcTrapUpper k b θ := by
      unfold wcTrapUpper
      exact div_pos (mul_pos hk hE) (by linarith)
    have hhi_lt : wcTrapUpper k b θ < k / 2 := by
      unfold wcTrapUpper
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hk, hE]
    refine ⟨hlo_neg, hhi_pos, hhi_lt, ?_, ?_⟩
    · intro U x hU
      have hlo_eq : wcTrapLower k b θ = -k / E := by
        unfold wcTrapLower
        have harg : -b * θ = -(b * θ) := by ring
        rw [harg, Real.exp_neg]
        dsimp only [E]
        ring
      have hU' : U ≤ -k / E := by rwa [hlo_eq] at hU
      have hUE : U * E ≤ -k := by
        have := mul_le_mul_of_nonneg_right hU' (le_of_lt hE)
        rwa [div_mul_cancel₀ _ (ne_of_gt hE)] at this
      have hkU : 0 < k - U := by
        have hUneg : U < 0 := lt_of_le_of_lt hU hlo_neg
        linarith
      have hH_gt : -wcShift b θ < wcSigmoid b θ x := (wcSigmoid_bounds b θ x).1
      unfold wcPopRHS
      apply mul_pos (one_div_pos.mpr hτ)
      have h1 : -U + (k - U) * (-wcShift b θ) < -U + (k - U) * wcSigmoid b θ x := by
        nlinarith [hkU, hH_gt]
      have h2 : 0 ≤ -U + (k - U) * (-wcShift b θ) := by
        rw [hc_eq]
        have hrew : -U + (k - U) * -(1 / (1 + E)) = (-U * E - k) / (1 + E) := by
          field_simp [show 1 + E ≠ 0 by linarith]
          ring
        rw [hrew]
        exact div_nonneg (by linarith) (by linarith)
      linarith
    · intro U x hU
      have hH := wcSigmoid_bounds b θ x
      unfold wcPopRHS
      apply mul_neg_of_pos_of_neg (one_div_pos.mpr hτ)
      rcases lt_trichotomy U k with hkU | rfl | hkU
      · have h1 : -U + (k - U) * wcSigmoid b θ x < -U + (k - U) * (1 - wcShift b θ) := by
          nlinarith [show 0 < k - U by linarith, hH.2]
        have h2 : -U + (k - U) * (1 - wcShift b θ) ≤ 0 := by
          rw [hc_eq]
          have hrew : -U + (k - U) * (1 - 1 / (1 + E)) = (k * E - (2 * E + 1) * U) / (1 + E) := by
            field_simp [show 1 + E ≠ 0 by linarith]
            ring
          rw [hrew]
          apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
          unfold wcTrapUpper at hU
          have hmul := (div_le_iff₀ (show 0 < 2 * E + 1 by linarith)).mp hU
          linarith
        linarith
      · linarith
      · have h1 : -U + (k - U) * wcSigmoid b θ x < -U + (k - U) * (-wcShift b θ) := by
          nlinarith [show k - U < 0 by linarith, hH.1]
        have h2 : -U + (k - U) * (-wcShift b θ) < 0 := by
          rw [hc_eq]
          have hrew : -U + (k - U) * -(1 / (1 + E)) = -(U * E + k) / (1 + E) := by
            field_simp [show 1 + E ≠ 0 by linarith]
            ring
          rw [hrew]
          exact div_neg_of_neg_of_pos (by nlinarith [hk, hE, hkU]) (by linarith)
        linarith
  · -- Part 3: Exact closed-form exponential convergence of cerebellar DCN Eq. (14)
    intro τ k b θ ext E0 hτ hk hb hext
    have h0 : wcSigmoid b θ 0 = 0 := by
      unfold wcSigmoid wcShift
      have hneg : -b * ((0 : ℝ) - θ) = b * θ := by ring
      rw [hneg, sub_self]
    have hH_pos : 0 < wcSigmoid b θ ext := by
      rw [← h0]; exact wcSigmoid_strictMono hb θ hext
    have hH_lt : wcSigmoid b θ ext < 1 - wcShift b θ := (wcSigmoid_bounds b θ ext).2
    have h1pH : 0 < 1 + wcSigmoid b θ ext := by linarith
    have heq_pos : 0 < dcnEq k b θ ext :=
      div_pos (mul_pos hk hH_pos) h1pH
    have heq_lt : dcnEq k b θ ext < wcTrapUpper k b θ := by
      unfold dcnEq wcTrapUpper
      set E : ℝ := Real.exp (b * θ)
      have hE : 0 < E := Real.exp_pos _
      have h1mc : 1 - wcShift b θ = E / (1 + E) := by
        unfold wcShift
        field_simp [show 1 + E ≠ 0 by linarith]
        ring
      have hH_ltE : wcSigmoid b θ ext < E / (1 + E) := by rwa [h1mc] at hH_lt
      rw [div_lt_div_iff₀ h1pH (by linarith)]
      have hcross : wcSigmoid b θ ext * (1 + E) < E :=
        (lt_div_iff₀ (by linarith)).mp hH_ltE
      nlinarith [hk, hE, hcross]
    have hrate_gt : 1 / τ < dcnRate τ b θ ext := by
      unfold dcnRate
      exact div_lt_div_of_pos_right (by linarith) hτ
    have hrate_pos : 0 < dcnRate τ b θ ext := lt_trans (one_div_pos.mpr hτ) hrate_gt
    refine ⟨heq_pos, heq_lt, hrate_gt, ?_, ?_, ?_⟩
    · unfold dcnSol; simp
    · intro t
      unfold dcnSol
      have hlin : HasDerivAt (fun s : ℝ => -dcnRate τ b θ ext * s) (-dcnRate τ b θ ext) t := by
        have h := (hasDerivAt_id' t).const_mul (-dcnRate τ b θ ext)
        exact h.congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (-dcnRate τ b θ ext * s))
          (Real.exp (-dcnRate τ b θ ext * t) * (-dcnRate τ b θ ext)) t :=
        hlin.exp
      have htot := (hasDerivAt_const t (dcnEq k b θ ext)).add
        (hexp.const_mul (E0 - dcnEq k b θ ext))
      refine htot.congr_deriv ?_
      unfold wcPopRHS dcnEq dcnRate
      field_simp [ne_of_gt hτ, ne_of_gt h1pH]
      ring
    · unfold dcnSol
      have hlin : Tendsto (fun t : ℝ => -dcnRate τ b θ ext * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      have hexp : Tendsto (fun t : ℝ => Real.exp (-dcnRate τ b θ ext * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hlim : Tendsto (fun t : ℝ =>
          dcnEq k b θ ext + (E0 - dcnEq k b θ ext) * Real.exp (-dcnRate τ b θ ext * t))
          atTop (𝓝 (dcnEq k b θ ext + (E0 - dcnEq k b θ ext) * 0)) :=
        tendsto_const_nhds.add (hexp.const_mul (E0 - dcnEq k b θ ext))
      simpa using hlim
  · -- Part 4: Verbatim Erratum 5b (Eq. 13 H_e vs H_i sign-reversing mismatch on I_Rt)
    constructor
    · -- At x = 2: H_i(2) < H_e(2)
      unfold wcSigmoid wcShift witnessTable2Healthy
      have ha3 : -((13 : ℝ) / 10) * (2 - 4) = (26 : ℝ) / 10 := by norm_num
      have ha4 : ((13 : ℝ) / 10) * 4 = (52 : ℝ) / 10 := by norm_num
      have he_lo : (6 : ℝ) / 5 ≤ Real.exp ((1 : ℝ) / 5) := by
        linarith [Real.add_one_le_exp ((1 : ℝ) / 5)]
      have he_hi : Real.exp ((1 : ℝ) / 5) ≤ (5 : ℝ) / 4 := by
        have h := exp_le_inv_one_sub (show (1 : ℝ) / 5 < 1 by norm_num)
        norm_num at h
        exact h
      have h26 : Real.exp ((26 : ℝ) / 10) ≤ ((5 : ℝ) / 4) ^ 13 := by
        have hp : Real.exp ((26 : ℝ) / 10) = (Real.exp ((1 : ℝ) / 5)) ^ 13 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hp]
        exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_hi 13
      have h34 : ((6 : ℝ) / 5) ^ 17 ≤ Real.exp ((34 : ℝ) / 10) := by
        have hp : Real.exp ((34 : ℝ) / 10) = (Real.exp ((1 : ℝ) / 5)) ^ 17 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hp]
        exact pow_le_pow_left₀ (by norm_num) he_lo 17
      have h52 : ((6 : ℝ) / 5) ^ 26 ≤ Real.exp ((52 : ℝ) / 10) := by
        have hp : Real.exp ((52 : ℝ) / 10) = (Real.exp ((1 : ℝ) / 5)) ^ 26 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hp]
        exact pow_le_pow_left₀ (by norm_num) he_lo 26
      have hterm1 : 1 / (1 + Real.exp (-((2 : ℝ)) * (2 - (37 : ℝ) / 10))) ≤
          1 / (1 + ((6 : ℝ) / 5) ^ 17) := by
        have heq : -((2 : ℝ)) * (2 - (37 : ℝ) / 10) = (34 : ℝ) / 10 := by norm_num
        rw [heq]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hterm2 : 1 / (1 + Real.exp ((13 : ℝ) / 10 * 4)) ≤
          1 / (1 + ((6 : ℝ) / 5) ^ 26) := by
        rw [ha4]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hterm3 : 1 / (1 + ((5 : ℝ) / 4) ^ 13) ≤
          1 / (1 + Real.exp (-((13 : ℝ) / 10) * (2 - 4))) := by
        rw [ha3]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hterm4 : 0 < 1 / (1 + Real.exp ((2 : ℝ) * ((37 : ℝ) / 10))) := by positivity
      have hnum : 1 / (1 + ((6 : ℝ) / 5) ^ 17) + 1 / (1 + ((6 : ℝ) / 5) ^ 26) <
          1 / (1 + ((5 : ℝ) / 4) ^ 13) := by norm_num
      linarith
    · -- At x = 3.7 = theta_i: H_e(3.7) < H_i(3.7) by pure exp monotonicity
      unfold wcSigmoid wcShift witnessTable2Healthy
      have h1 : 1 / (1 + Real.exp (-((13 : ℝ) / 10) * ((37 : ℝ) / 10 - 4))) < 1 / 2 := by
        have hexp : 1 < Real.exp (-((13 : ℝ) / 10) * ((37 : ℝ) / 10 - 4)) :=
          Real.one_lt_exp_iff.mpr (by norm_num)
        exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      have h2 : 1 / (1 + Real.exp ((2 : ℝ) * ((37 : ℝ) / 10))) <
          1 / (1 + Real.exp ((13 : ℝ) / 10 * 4)) := by
        have hexp : Real.exp ((13 : ℝ) / 10 * 4) < Real.exp ((2 : ℝ) * ((37 : ℝ) / 10)) :=
          Real.exp_lt_exp.mpr (by norm_num)
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have h3 : 1 / (1 + Real.exp (-((2 : ℝ)) * ((37 : ℝ) / 10 - (37 : ℝ) / 10))) = 1 / 2 := by
        norm_num
      linarith
  · -- Part 5: Verbatim Erratum 5d (Eq. 21 voltage vs population activity confusion)
    intro V_Sn E_Sn hV hE
    have h0 : wcSigmoid witnessTable2Parkinsonian.bi witnessTable2Parkinsonian.θi 0 = 0 := by
      unfold wcSigmoid wcShift
      have hneg : -witnessTable2Parkinsonian.bi * ((0 : ℝ) - witnessTable2Parkinsonian.θi) =
          witnessTable2Parkinsonian.bi * witnessTable2Parkinsonian.θi := by ring
      rw [hneg, sub_self]
    have hmono := wcSigmoid_strictMono witnessTable2Parkinsonian.bi_pos witnessTable2Parkinsonian.θi
    have hw9 : 0 < witnessTable2Parkinsonian.w9 := by
      unfold witnessTable2Parkinsonian; norm_num
    exact ⟨by rw [← h0]; exact hmono (mul_neg_of_pos_of_neg hw9 hV),
           by rw [← h0]; exact hmono (mul_pos hw9 hE)⟩

/-! ### Theorem 5: DBS Pulse Train Support, Duty-Cycle Fold-Over, Loop-Gain Attenuation & Erratum 6 -/

/-- **Suite 5 (Eqs. 19-21, lines 203-206 & 264)**:
    1. Exact `rho_D`-periodicity and binary range `{0, i_D}` of Eq. (19);
    2. **Exact Phase-Shifted Support & Fold-Over Characterization on `[0, rho_D)`**:
       - For `0 < delta_D < rho_D / 2`: `I_DBS(t) = i_D <-> t in [rho_D / 2 - delta_D, rho_D / 2)`
         (exact width `delta_D`, trailing edge of positive half-cycle);
       - For `rho_D / 2 < delta_D < rho_D`: `I_DBS(t) = i_D <-> t in (0, rho_D - delta_D]`
         (exact folded width `rho_D - delta_D < delta_D`);
    3. Exact duty-cycle ceiling `dbsDutyCycle delta_D rho_D <= 1/2` and `dbsMeanCurrent <= i_D / 2`,
       strict linear frequency scaling for `delta_D <= rho_D / 2`, and **Verbatim Erratum 6**:
       Sec. 2.3's `rho_D = 6 ms` gives `f = 500/3 Hz != 120 Hz` and `I_avg = 20 uA/cm^2`,
       exceeding Sec. 3.1's `120 Hz` (`I_avg = 14.4 uA/cm^2`) by exact factor `25/18`;
    4. **High-Frequency Wilson-Cowan DBS Averaging & Loop-Gain Attenuation (Repaired Eq. 21)**:
       For `D in (0, 1/2]` and `i_D > 0`, `wcDBSAvgSigmoid` strictly elevates GPi tonic drive
       monotonically in `D` and `i_D`, while for every `x` with `x + i_D / 2 > theta_i` (covering
       all physiological STN-D1 inputs under `i_D = 200`), high-frequency DBS **strictly attenuates**
       the STN->GPi synaptic feedback gain `wcDBSAvgSigmoidDeriv < wcSigmoidDeriv` monotonically
       with increasing duty cycle `D`! -/
theorem solution_dbs_pulse_train_duty_cycle_averaging_and_erratum6 :
    (∀ iD ρD δD t : ℝ, 0 < ρD →
      iDBS iD ρD δD (t + ρD) = iDBS iD ρD δD t ∧
      (iDBS iD ρD δD t = 0 ∨ iDBS iD ρD δD t = iD)) ∧
    (∀ iD ρD δD t : ℝ, 0 < iD → 0 < ρD → 0 ≤ t → t < ρD →
      (0 < δD → δD < ρD / 2 →
        (iDBS iD ρD δD t = iD ↔ ρD / 2 - δD ≤ t ∧ t < ρD / 2)) ∧
      (ρD / 2 < δD → δD < ρD →
        (iDBS iD ρD δD t = iD ↔ 0 < t ∧ t ≤ ρD - δD))) ∧
    ((∀ iD δD ρD : ℝ, 0 < iD → 0 < δD → δD < ρD →
        0 < dbsDutyCycle δD ρD ∧ dbsDutyCycle δD ρD ≤ 1 / 2 ∧
        dbsMeanCurrent iD δD ρD ≤ iD / 2 ∧
        (δD ≤ ρD / 2 → dbsMeanCurrent iD δD ρD = iD * δD / ρD)) ∧
     dbsFreqHz witnessDBS_rhoD_Sec23 = (500 : ℝ) / 3 ∧
     dbsFreqHz witnessDBS_rhoD_120Hz = 120 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_Sec23 /
       dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_120Hz = (25 : ℝ) / 18 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 3) <
       dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 80) ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 80) <
       dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 120) ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 120) <
       dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 180)) ∧
    (∀ b θ x iD D : ℝ, 0 < b → 0 < iD → 0 < D → D ≤ 1 / 2 →
      wcSigmoid b θ x < wcDBSAvgSigmoid b θ x iD D ∧
      wcDBSAvgSigmoid b θ x iD D < 1 - wcShift b θ ∧
      (∀ D2 : ℝ, D < D2 → D2 ≤ 1 / 2 →
        wcDBSAvgSigmoid b θ x iD D < wcDBSAvgSigmoid b θ x iD D2) ∧
      wcDBSAvgSigmoidDeriv b θ x iD D ≤
        (1 - D) * (b / 4) + D * b * Real.exp (-b * (x + iD - θ)) ∧
      (θ < x + iD / 2 →
        wcDBSAvgSigmoidDeriv b θ x iD D < wcSigmoidDeriv b θ x ∧
        (∀ D2 : ℝ, D < D2 → D2 ≤ 1 / 2 →
          wcDBSAvgSigmoidDeriv b θ x iD D2 < wcDBSAvgSigmoidDeriv b θ x iD D))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Periodicity and binary range
    intro iD ρD δD t hρ
    have h1 : 2 * Real.pi * (t + ρD) / ρD = 2 * Real.pi * t / ρD + 2 * Real.pi := by
      field_simp [ne_of_gt hρ]
    have h2 : 2 * Real.pi * (t + ρD + δD) / ρD = 2 * Real.pi * (t + δD) / ρD + 2 * Real.pi := by
      field_simp [ne_of_gt hρ]
      ring
    constructor
    · unfold iDBS
      rw [h1, h2, Real.sin_add_two_pi, Real.sin_add_two_pi]
    · unfold iDBS heaviside
      split_ifs <;> simp
  · -- Part 2: Exact support on [0, rho_D) in both regimes
    intro iD ρD δD t hiD hρ ht0 htρ
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsin_pos_iff : ∀ u : ℝ, 0 ≤ u → u < ρD →
        (0 < Real.sin (2 * Real.pi * u / ρD) ↔ 0 < u ∧ u < ρD / 2) := by
      intro u hu0 huρ
      constructor
      · intro hsin
        have hu_pos : 0 < u := by
          rcases eq_or_lt_of_le hu0 with rfl | hlt
          · simp at hsin
          · exact hlt
        have hu_lt : u < ρD / 2 := by
          by_contra hge
          push Not at hge
          have harg1 : Real.pi ≤ 2 * Real.pi * u / ρD := by
            rw [le_div_iff₀ hρ]
            nlinarith [hpi]
          have harg2 : 2 * Real.pi * u / ρD < 2 * Real.pi := by
            rw [div_lt_iff₀ hρ]
            nlinarith [hpi]
          have hsin_nonpos : Real.sin (2 * Real.pi * u / ρD) ≤ 0 := by
            have hrew : Real.sin (2 * Real.pi * u / ρD) =
                -Real.sin (2 * Real.pi * u / ρD - Real.pi) := by
              rw [Real.sin_sub_pi]; ring
            rw [hrew]
            have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
              (x := 2 * Real.pi * u / ρD - Real.pi) (by linarith) (by linarith)
            linarith
          linarith
        exact ⟨hu_pos, hu_lt⟩
      · rintro ⟨hu_pos, hu_lt⟩
        apply Real.sin_pos_of_pos_of_lt_pi
        · exact div_pos (mul_pos (mul_pos two_pos hpi) hu_pos) hρ
        · rw [div_lt_iff₀ hρ]
          nlinarith [hpi]
    have hDBS_iff : iDBS iD ρD δD t = iD ↔
        0 < Real.sin (2 * Real.pi * t / ρD) ∧
        Real.sin (2 * Real.pi * (t + δD) / ρD) ≤ 0 := by
      unfold iDBS heaviside
      split_ifs with h1 h2
      · constructor
        · intro h; exfalso; linarith
        · rintro ⟨_, hle⟩; exfalso; linarith
      · simp only [mul_one, sub_zero, true_iff]
        exact ⟨h1, not_lt.mp h2⟩
      · constructor
        · intro h; exfalso; linarith
        · rintro ⟨hpos, _⟩; exfalso; exact h1 hpos
      · constructor
        · intro h; exfalso; linarith
        · rintro ⟨hpos, _⟩; exfalso; exact h1 hpos
    constructor
    · -- Regime A: 0 < δD < ρD / 2
      intro hδ0 hδhalf
      rw [hDBS_iff, hsin_pos_iff t ht0 htρ]
      constructor
      · rintro ⟨⟨ht_pos, ht_half⟩, hsin2⟩
        have htd_lt : t + δD < ρD := by linarith
        have htd_pos : 0 ≤ t + δD := by linarith
        have hnotpos : ¬ (0 < Real.sin (2 * Real.pi * (t + δD) / ρD)) := not_lt.mpr hsin2
        rw [hsin_pos_iff (t + δD) htd_pos htd_lt] at hnotpos
        have hge : ρD / 2 ≤ t + δD := by
          by_contra hlt
          push Not at hlt
          exact hnotpos ⟨by linarith, hlt⟩
        exact ⟨by linarith, ht_half⟩
      · rintro ⟨ht_lo, ht_half⟩
        have ht_pos : 0 < t := by linarith
        have htd_pos : 0 ≤ t + δD := by linarith
        have htd_lt : t + δD < ρD := by linarith
        have hnotpos : ¬ (0 < Real.sin (2 * Real.pi * (t + δD) / ρD)) := by
          rw [hsin_pos_iff (t + δD) htd_pos htd_lt]
          rintro ⟨_, hlt⟩
          linarith
        exact ⟨⟨ht_pos, ht_half⟩, not_lt.mp hnotpos⟩
    · -- Regime B: ρD / 2 < δD < ρD (fold-over!)
      intro hδhalf hδρ
      rw [hDBS_iff, hsin_pos_iff t ht0 htρ]
      constructor
      · rintro ⟨⟨ht_pos, ht_half⟩, hsin2⟩
        refine ⟨ht_pos, ?_⟩
        by_contra hgt
        push Not at hgt
        have hshift : 2 * Real.pi * (t + δD) / ρD =
            2 * Real.pi * (t + δD - ρD) / ρD + 2 * Real.pi := by
          field_simp [ne_of_gt hρ]
          ring
        rw [hshift, Real.sin_add_two_pi] at hsin2
        have hpos2 : 0 < Real.sin (2 * Real.pi * (t + δD - ρD) / ρD) := by
          rw [hsin_pos_iff (t + δD - ρD) (by linarith) (by linarith)]
          exact ⟨by linarith, by linarith⟩
        linarith
      · rintro ⟨ht_pos, ht_hi⟩
        have ht_half : t < ρD / 2 := by linarith
        refine ⟨⟨ht_pos, ht_half⟩, ?_⟩
        have harg1 : Real.pi < 2 * Real.pi * (t + δD) / ρD := by
          rw [lt_div_iff₀ hρ]
          nlinarith [hpi]
        have harg2 : 2 * Real.pi * (t + δD) / ρD ≤ 2 * Real.pi := by
          rw [div_le_iff₀ hρ]
          nlinarith [hpi]
        have hrew : Real.sin (2 * Real.pi * (t + δD) / ρD) =
            -Real.sin (2 * Real.pi * (t + δD) / ρD - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [hrew]
        have hnn := Real.sin_nonneg_of_nonneg_of_le_pi
          (x := 2 * Real.pi * (t + δD) / ρD - Real.pi) (by linarith) (by linarith)
        linarith
  · -- Part 3: Duty-cycle ceiling & Verbatim Erratum 6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro iD δD ρD hiD hδ0 hδρ
      have hρ : 0 < ρD := lt_trans hδ0 hδρ
      have hw_pos : 0 < dbsEffectiveWidth δD ρD := by
        unfold dbsEffectiveWidth
        exact lt_min hδ0 (by linarith)
      have hw_le : dbsEffectiveWidth δD ρD ≤ ρD / 2 := by
        unfold dbsEffectiveWidth
        by_cases h : δD ≤ ρD / 2
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) (by linarith)
      have hd_pos : 0 < dbsDutyCycle δD ρD := div_pos hw_pos hρ
      have hd_le : dbsDutyCycle δD ρD ≤ 1 / 2 := by
        unfold dbsDutyCycle
        rw [div_le_div_iff₀ hρ (by norm_num)]
        linarith
      refine ⟨hd_pos, hd_le, ?_, ?_⟩
      · unfold dbsMeanCurrent; nlinarith
      · intro hle
        unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
        rw [min_eq_left (by linarith)]
        ring
    · unfold dbsFreqHz witnessDBS_rhoD_Sec23; norm_num
    · unfold dbsFreqHz witnessDBS_rhoD_120Hz; norm_num
    · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
        witnessDBS_iD witnessDBS_deltaD witnessDBS_rhoD_Sec23 witnessDBS_rhoD_120Hz
      norm_num
    · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
        witnessDBS_iD witnessDBS_deltaD
      norm_num
    · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
        witnessDBS_iD witnessDBS_deltaD
      norm_num
    · unfold dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
        witnessDBS_iD witnessDBS_deltaD
      norm_num
  · -- Part 4: High-frequency Wilson-Cowan DBS averaging & synaptic loop-gain attenuation
    intro b θ x iD D hb hiD hD0 hDhalf
    have hH_lt : wcSigmoid b θ x < wcSigmoid b θ (x + iD) :=
      wcSigmoid_strictMono hb θ (by linarith)
    have hH_ub1 : wcSigmoid b θ x < 1 - wcShift b θ := (wcSigmoid_bounds b θ x).2
    have hH_ub2 : wcSigmoid b θ (x + iD) < 1 - wcShift b θ := (wcSigmoid_bounds b θ (x + iD)).2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold wcDBSAvgSigmoid; nlinarith
    · unfold wcDBSAvgSigmoid; nlinarith
    · intro D2 hDlt _
      unfold wcDBSAvgSigmoid; nlinarith
    · unfold wcDBSAvgSigmoidDeriv
      have hd1 : wcSigmoidDeriv b θ x ≤ b / 4 := (wcSigmoidDeriv_bounds hb θ x).2
      have hd2 : wcSigmoidDeriv b θ (x + iD) ≤ b * Real.exp (-b * (x + iD - θ)) := by
        unfold wcSigmoidDeriv
        have hden : (1 : ℝ) ≤ (1 + Real.exp (-b * (x + iD - θ))) ^ 2 := by
          have he : 0 < Real.exp (-b * (x + iD - θ)) := Real.exp_pos _
          nlinarith
        exact div_le_self (by positivity) hden
      nlinarith
    · intro hmid
      have hgain_lt : wcSigmoidDeriv b θ (x + iD) < wcSigmoidDeriv b θ x := by
        unfold wcSigmoidDeriv
        set a : ℝ := Real.exp (-b * (x - θ))
        set c : ℝ := Real.exp (-b * (x + iD - θ))
        have ha : 0 < a := Real.exp_pos _
        have hc : 0 < c := Real.exp_pos _
        have hac : c < a := Real.exp_lt_exp.mpr (by nlinarith)
        have hprod_lt : a * c < 1 := by
          have hprod_eq : a * c = Real.exp (-b * (2 * x + iD - 2 * θ)) := by
            dsimp only [a, c]
            rw [← Real.exp_add]
            congr 1; ring
          rw [hprod_eq]
          exact Real.exp_lt_one_iff.mpr (by nlinarith)
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hfact : b * a * (1 + c) ^ 2 - b * c * (1 + a) ^ 2 =
            b * (a - c) * (1 - a * c) := by ring
        have hpos : 0 < b * (a - c) * (1 - a * c) :=
          mul_pos (mul_pos hb (by linarith)) (by linarith)
        linarith
      constructor
      · unfold wcDBSAvgSigmoidDeriv; nlinarith
      · intro D2 hDlt _
        unfold wcDBSAvgSigmoidDeriv; nlinarith

/-! ### Theorem 6: Healthy vs Parkinsonian Shift, 7D Volume Contraction & 2D STN-GPe No-Hopf -/

/-- **Suite 6 (Table 2 & Eqs. 11-17)**:
    1. Exact Healthy-to-Parkinsonian drive contractions (`w_4: 25 -> 20`, `w_7: 19 -> 5`) yield
       strictly reduced cerebellar drive `w_4^PD E_Dn^* < w_4^H E_Dn^*` (exact deficit `5 E_Dn^*`)
       and strictly reduced STN->GPe drive `w_7^PD E_Sn < w_7^H E_Sn` (exact deficit `14 E_Sn`);
    2. Throughout the absorbing box (`IGe <= k_i`), EVERY diagonal entry of the 7-population
       Wilson-Cowan Jacobian is strictly negative, yielding strict global negative divergence
       `tr(J) < 0` (Bendixson-Liouville phase-space volume contraction) and exact decoupled
       negative cerebellar DCN eigenvalue `lambda_Dn = -(1 + H_e(ext)) / tau_Dn < -1 / tau_Dn`;
    3. **2D STN-GPe No-Hopf Theorem (Routh-Hurwitz)**: Throughout the absorbing box
       (`IGe <= k_i`, `ESn <= k_e`), the 2D STN-GPe indirect subloop Jacobian ALWAYS satisfies
       `stnGpeTrace < 0` and `stnGpeDet > 0`, ruling out autonomous 2D Hopf bifurcation and
       proving that sustained Parkinsonian beta oscillations require the full multi-node
       cortex-thalamus-basal-ganglia loop! -/
theorem solution_healthy_vs_parkinsonian_jacobian_and_pathway_imbalance :
    (let EDnStar := dcnEq witnessTable2Healthy.ke witnessTable2Healthy.be
       witnessTable2Healthy.θe witnessTable2Healthy.ext
     witnessTable2Parkinsonian.w4 / witnessTable2Healthy.w4 = 4 / 5 ∧
     witnessTable2Parkinsonian.w7 / witnessTable2Healthy.w7 = 5 / 19 ∧
     witnessTable2Parkinsonian.w4 * EDnStar < witnessTable2Healthy.w4 * EDnStar ∧
     witnessTable2Healthy.w4 * EDnStar - witnessTable2Parkinsonian.w4 * EDnStar = 5 * EDnStar ∧
     (∀ ESn : ℝ, 0 < ESn →
       witnessTable2Parkinsonian.w7 * ESn < witnessTable2Healthy.w7 * ESn ∧
       witnessTable2Healthy.w7 * ESn - witnessTable2Parkinsonian.w7 * ESn = 14 * ESn)) ∧
    (∀ (p : WCNetworkParams) (IGe ESn xCx xTh xRt xGe xGi xSn : ℝ),
      IGe ≤ p.ki → ESn ≤ p.ke →
      wcJacDiag p.τCx p.be p.θe xCx < -(1 - wcShift p.be p.θe) / p.τCx ∧
      wcJacDiag p.τTh p.be p.θe xTh < -(1 - wcShift p.be p.θe) / p.τTh ∧
      wcJacDiag p.τRt p.bi p.θi xRt < -(1 - wcShift p.bi p.θi) / p.τRt ∧
      wcJacDiag p.τDn p.be p.θe p.ext < -(1 / p.τDn) ∧
      wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe < -(1 - wcShift p.bi p.θi) / p.τGe ∧
      wcJacDiag p.τGi p.bi p.θi xGi < -(1 - wcShift p.bi p.θi) / p.τGi ∧
      wcJacDiag p.τSn p.be p.θe xSn < -(1 - wcShift p.be p.θe) / p.τSn ∧
      wcJacTrace7 p IGe xCx xTh xRt xGe xGi xSn < 0 ∧
      stnGpeTrace p IGe xGe xSn < 0 ∧
      0 < stnGpeDet p IGe ESn xGe xSn) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Healthy vs Parkinsonian Table 2 contractions
    intro EDnStar
    have hEDn_pos : 0 < EDnStar := nonvacuous.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold witnessTable2Parkinsonian witnessTable2Healthy; norm_num
    · unfold witnessTable2Parkinsonian witnessTable2Healthy; norm_num
    · unfold witnessTable2Parkinsonian witnessTable2Healthy
      nlinarith
    · unfold witnessTable2Parkinsonian witnessTable2Healthy
      ring
    · intro ESn hESn
      unfold witnessTable2Parkinsonian witnessTable2Healthy
      exact ⟨by nlinarith, by ring⟩
  · -- Part 2: 7D Jacobian negative diagonal/trace & 2D STN-GPe Routh-Hurwitz No-Hopf
    intro p IGe ESn xCx xTh xRt xGe xGi xSn hIGe hESn
    have hce_lt : wcShift p.be p.θe < 1 := by
      unfold wcShift
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_pos (p.be * p.θe)]
    have hci_lt : wcShift p.bi p.θi < 1 := by
      unfold wcShift
      rw [div_lt_one (by positivity)]
      linarith [Real.exp_pos (p.bi * p.θi)]
    have hdiag_e : ∀ τ x : ℝ, 0 < τ →
        wcJacDiag τ p.be p.θe x < -(1 - wcShift p.be p.θe) / τ := by
      intro τ x hτ
      unfold wcJacDiag
      have hH := (wcSigmoid_bounds p.be p.θe x).1
      exact div_lt_div_of_pos_right (by linarith) hτ
    have hdiag_i : ∀ τ x : ℝ, 0 < τ →
        wcJacDiag τ p.bi p.θi x < -(1 - wcShift p.bi p.θi) / τ := by
      intro τ x hτ
      unfold wcJacDiag
      have hH := (wcSigmoid_bounds p.bi p.θi x).1
      exact div_lt_div_of_pos_right (by linarith) hτ
    have hCx := hdiag_e p.τCx xCx p.τ_pos.1
    have hTh := hdiag_e p.τTh xTh p.τ_pos.2.1
    have hRt := hdiag_i p.τRt xRt p.τ_pos.2.2.1
    have hGi := hdiag_i p.τGi xGi p.τ_pos.2.2.2.2.2.1
    have hSn := hdiag_e p.τSn xSn p.τ_pos.2.2.2.2.2.2
    have hDn : wcJacDiag p.τDn p.be p.θe p.ext < -(1 / p.τDn) := by
      unfold wcJacDiag
      have h0 : wcSigmoid p.be p.θe 0 = 0 := by
        unfold wcSigmoid wcShift
        have hneg : -p.be * ((0 : ℝ) - p.θe) = p.be * p.θe := by ring
        rw [hneg, sub_self]
      have hH_pos : 0 < wcSigmoid p.be p.θe p.ext := by
        rw [← h0]; exact wcSigmoid_strictMono p.be_pos p.θe p.ext_pos
      have hlt := div_lt_div_of_pos_right (show -(1 + wcSigmoid p.be p.θe p.ext) < -1 by linarith)
        p.τ_pos.2.2.2.1
      have hrew : (-1 : ℝ) / p.τDn = -(1 / p.τDn) := by ring
      linarith
    have hGe : wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe < -(1 - wcShift p.bi p.θi) / p.τGe := by
      unfold wcJacDiagGe
      have hH := (wcSigmoid_bounds p.bi p.θi xGe).1
      have hself : 0 ≤ (p.ki - IGe) * p.w8 * wcSigmoidDeriv p.bi p.θi xGe :=
        mul_nonneg (mul_nonneg (by linarith) (le_of_lt p.w_pos.2.2.2.2.2.2.2.1))
          (le_of_lt (wcSigmoidDeriv_bounds p.bi_pos p.θi xGe).1)
      exact div_lt_div_of_pos_right (by linarith) p.τ_pos.2.2.2.2.1
    have hneg_Cx : wcJacDiag p.τCx p.be p.θe xCx < 0 :=
      lt_trans hCx (div_neg_of_neg_of_pos (by linarith) p.τ_pos.1)
    have hneg_Th : wcJacDiag p.τTh p.be p.θe xTh < 0 :=
      lt_trans hTh (div_neg_of_neg_of_pos (by linarith) p.τ_pos.2.1)
    have hneg_Rt : wcJacDiag p.τRt p.bi p.θi xRt < 0 :=
      lt_trans hRt (div_neg_of_neg_of_pos (by linarith) p.τ_pos.2.2.1)
    have hneg_Dn : wcJacDiag p.τDn p.be p.θe p.ext < 0 :=
      lt_trans hDn (by have := one_div_pos.mpr p.τ_pos.2.2.2.1; linarith)
    have hneg_Ge : wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe < 0 :=
      lt_trans hGe (div_neg_of_neg_of_pos (by linarith) p.τ_pos.2.2.2.2.1)
    have hneg_Gi : wcJacDiag p.τGi p.bi p.θi xGi < 0 :=
      lt_trans hGi (div_neg_of_neg_of_pos (by linarith) p.τ_pos.2.2.2.2.2.1)
    have hneg_Sn : wcJacDiag p.τSn p.be p.θe xSn < 0 :=
      lt_trans hSn (div_neg_of_neg_of_pos (by linarith) p.τ_pos.2.2.2.2.2.2)
    have htr7 : wcJacTrace7 p IGe xCx xTh xRt xGe xGi xSn < 0 := by
      unfold wcJacTrace7; linarith
    have htr2 : stnGpeTrace p IGe xGe xSn < 0 := by
      unfold stnGpeTrace; linarith
    have hdet2 : 0 < stnGpeDet p IGe ESn xGe xSn := by
      unfold stnGpeDet wcJacGeSn wcJacSnGe
      have hdiag_prod : 0 < wcJacDiagGe p.τGe p.ki p.w8 p.bi p.θi IGe xGe *
          wcJacDiag p.τSn p.be p.θe xSn :=
        mul_pos_of_neg_of_neg hneg_Ge hneg_Sn
      have hGeSn_nn : 0 ≤ (p.ki - IGe) * p.w7 * wcSigmoidDeriv p.bi p.θi xGe / p.τGe :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt p.w_pos.2.2.2.2.2.2.1))
          (le_of_lt (wcSigmoidDeriv_bounds p.bi_pos p.θi xGe).1))
          (le_of_lt p.τ_pos.2.2.2.2.1)
      have hSnGe_nn : 0 ≤ (p.ke - ESn) * p.w11 * wcSigmoidDeriv p.be p.θe xSn / p.τSn :=
        div_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt p.w_pos.2.2.2.2.2.2.2.2.2.2))
          (le_of_lt (wcSigmoidDeriv_bounds p.be_pos p.θe xSn).1))
          (le_of_lt p.τ_pos.2.2.2.2.2.2)
      nlinarith
    exact ⟨hCx, hTh, hRt, hDn, hGe, hGi, hSn, htr7, htr2, hdet2⟩

/-! ### Theorem 7: Thalamic Relay Error Index & Quantitative Paper Parameter Witnesses -/

/-- **Suite 7 (Eq. 1, Tables 1-2, Secs. 2-3)**:
    1. Thalamic Error Index `EI = (n_miss + n_bad) / n_SMC` satisfies nonnegativity, exact
       perfect-relay equivalence (`EI = 0 <-> n_miss = 0 /\ n_bad = 0`), bounded reliability
       `R_Th in [0, 1]`, and strict monotonicity under reduction of GPi burst-induced errors;
    2. Thalamic subthreshold relay suppression threshold (Eq. 1): whenever synchronous GPi
       inhibition satisfies `g_{Gi->Th} * (V_Th - V_{Gi->Th}) * S_Gi > I_SMC`, the net
       thalamic synaptic+cortical drive `-I_{Gi->Th} + I_SMC` is strictly negative;
    3. Exact rational quantitative witnesses on Table 1 (`g_KirD1 / g_KirD2 = 5 / 4`, D2 lower
       Kir brake explaining higher D2 MSN excitability; exact applied current ordering
       `I_Snapp > I_Giapp > I_Geapp > I_D1ext > I_D2ext > I_FSIext`; repaired M-current
       time-constant ceiling `5000 / (9 * 3.209) = 5000000 / 28881 < 174 ms`) and exact
       clinical `3-180 Hz` DBS mean current values. -/
theorem solution_thalamic_relay_error_index_and_paper_quantitative_witnesses :
    (∀ nMiss nBad nSMC : ℝ, 0 ≤ nMiss → 0 ≤ nBad → 0 < nSMC →
      0 ≤ thalamicErrorIndex nMiss nBad nSMC ∧
      (thalamicErrorIndex nMiss nBad nSMC = 0 ↔ nMiss = 0 ∧ nBad = 0) ∧
      (nMiss + nBad ≤ nSMC →
        0 ≤ thalamicReliability nMiss nBad nSMC ∧ thalamicReliability nMiss nBad nSMC ≤ 1) ∧
      (∀ nMiss' nBad' : ℝ, nMiss' + nBad' < nMiss + nBad →
        thalamicErrorIndex nMiss' nBad' nSMC < thalamicErrorIndex nMiss nBad nSMC ∧
        thalamicReliability nMiss nBad nSMC < thalamicReliability nMiss' nBad' nSMC)) ∧
    (∀ gGiTh sSum VTh VGiTh I_SMC : ℝ,
      0 < gGiTh → VGiTh < VTh → 0 < I_SMC →
      (I_SMC / (gGiTh * (VTh - VGiTh)) < sSum ↔
        thalamicNetDrive gGiTh sSum VTh VGiTh I_SMC < 0)) ∧
    (witnessTable1MSN.g_KirD2 < witnessTable1MSN.g_KirD1 ∧
     witnessTable1MSN.g_KirD1 / witnessTable1MSN.g_KirD2 = 5 / 4 ∧
     witnessTable1MSN.I_FSIext < witnessTable1MSN.I_D2ext ∧
     witnessTable1MSN.I_D2ext < witnessTable1MSN.I_D1ext ∧
     witnessTable1MSN.I_D1ext < witnessTable1MSN.I_Geapp ∧
     witnessTable1MSN.I_Geapp < witnessTable1MSN.I_Giapp ∧
     witnessTable1MSN.I_Giapp < witnessTable1MSN.I_Snapp ∧
     5000 / (9 * witnessTable1MSN.Q) = (5000000 : ℝ) / 28881 ∧
     (5000000 : ℝ) / 28881 < 174 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 3) = (9 : ℝ) / 25 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 80) = (48 : ℝ) / 5 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 120) = (72 : ℝ) / 5 ∧
     dbsMeanCurrent witnessDBS_iD witnessDBS_deltaD (1000 / 180) = (108 : ℝ) / 5) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Thalamic Error Index & relay reliability
    intro nMiss nBad nSMC hM hB hS
    refine ⟨div_nonneg (by linarith) (le_of_lt hS), ?_, ?_, ?_⟩
    · unfold thalamicErrorIndex
      constructor
      · intro h
        have hsum : nMiss + nBad = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hS)
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨rfl, rfl⟩; simp
    · intro hle
      unfold thalamicReliability thalamicErrorIndex
      have h1 : (nMiss + nBad) / nSMC ≤ 1 := (div_le_one hS).mpr hle
      have h0 : 0 ≤ (nMiss + nBad) / nSMC := div_nonneg (by linarith) (le_of_lt hS)
      exact ⟨by linarith, by linarith⟩
    · intro nMiss' nBad' hlt
      unfold thalamicReliability thalamicErrorIndex
      have hdiv := div_lt_div_of_pos_right hlt hS
      exact ⟨hdiv, by linarith⟩
  · -- Part 2: Thalamic subthreshold GPi inhibition threshold
    intro gGiTh sSum VTh VGiTh I_SMC hg hV _
    unfold thalamicNetDrive
    have hpos : 0 < gGiTh * (VTh - VGiTh) := mul_pos hg (by linarith)
    rw [div_lt_iff₀ hpos]
    constructor <;> intro h <;> nlinarith
  · -- Part 3: Concrete rational Table 1 & clinical DBS witnesses
    unfold witnessTable1MSN dbsMeanCurrent dbsDutyCycle dbsEffectiveWidth
      witnessDBS_iD witnessDBS_deltaD
    norm_num

end

end BioProblems.ParkinsonBasalGangliaDBS
