import BioProblems.Statements.AnesthesiaNeuralFieldConsciousness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Formal Proofs for A Mechanistic Neural Field Theory of How Anesthesia Suppresses Consciousness

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and
auditing S. P. Hou, W. M. Haddad, N. Meskin & J. M. Bailey (2015),
*A Mechanistic Neural Field Theory of How Anesthesia Suppresses Consciousness:
Synaptic Drive Dynamics, Bifurcations, Attractors, and Partial State Equipartitioning*,
*Journal of Mathematical Neuroscience* 5:20, PMC4593994, PMID:26438186,
DOI:10.1186/s13408-015-0032-7:

1. `solution_sigmoid_and_invariant_box`
2. `solution_nullclines_unique_equilibrium_and_prop3_erratum1`
3. `solution_anesthetic_monotonicity_suppression_and_hopf_erratum2`
4. `solution_first_order_network_lyapunov_and_remark1_erratum3`
5. `solution_first_order_anesthetic_suppression_thm3`
6. `solution_second_order_erlang_and_erratum4`
7. `solution_section7_lmi_and_equilibrium_erratum5`
-/

namespace BioProblems.AnesthesiaNeuralFieldConsciousness

noncomputable section

/-! ### Private Helper Lemmas: Integrating Factors, Sigmoid Calculus & Exponential Bounds -/

/-- Integrating-factor lower envelope for a scalar first-order differential inequality
    `y'(t) + a * y(t) >= c` on `[t0, infinity)` with `a > 0`:
    `y(t) >= (y(t0) - c / a) * exp(-a * (t - t0)) + c / a`. -/
private lemma firstOrder_lower_envelope {y y' : ℝ → ℝ} {a c t0 : ℝ} (ha : 0 < a)
    (hderiv : ∀ t ≥ t0, HasDerivAt y (y' t) t)
    (hineq : ∀ t ≥ t0, c ≤ y' t + a * y t) :
    ∀ t ≥ t0, (y t0 - c / a) * Real.exp (-(a * (t - t0))) + c / a ≤ y t := by
  intro t ht
  let g : ℝ → ℝ := fun s => Real.exp (a * s) * (y s - c / a)
  have hg_deriv : ∀ s ∈ Set.Ici t0,
      HasDerivAt g (Real.exp (a * s) * (y' s + a * y s - c)) s := by
    intro s hs
    have h1 : HasDerivAt (fun u => Real.exp (a * u)) (Real.exp (a * s) * a) s := by
      have hlin : HasDerivAt (fun u => a * u) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      simpa [mul_comm] using hlin.exp
    have h2 : HasDerivAt (fun u => y u - c / a) (y' s) s := (hderiv s hs).sub_const (c / a)
    have hprod := h1.mul h2
    exact hprod.congr_deriv (by field_simp [ha.ne']; ring)
  have hmono : MonotoneOn g (Set.Ici t0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici t0)
    · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ici t0 := interior_subset hs
      exact (hg_deriv s hs').differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ici t0 := interior_subset hs
      rw [(hg_deriv s hs').deriv]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hineq s hs'))
  have hge : g t0 ≤ g t := hmono (le_refl t0) ht ht
  dsimp only [g] at hge
  have hexp_pos : 0 < Real.exp (a * t) := Real.exp_pos _
  have hdiv : Real.exp (a * t0) / Real.exp (a * t) * (y t0 - c / a) ≤ y t - c / a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hexp_pos]
    linarith
  have hexp_eq : Real.exp (a * t0) / Real.exp (a * t) = Real.exp (-(a * (t - t0))) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hexp_eq] at hdiv
  linarith

/-- Integrating-factor upper envelope for a scalar first-order differential inequality
    `y'(t) + a * y(t) <= c` on `[t0, infinity)` with `a > 0`:
    `y(t) <= (y(t0) - c / a) * exp(-a * (t - t0)) + c / a`. -/
private lemma firstOrder_upper_envelope {y y' : ℝ → ℝ} {a c t0 : ℝ} (ha : 0 < a)
    (hderiv : ∀ t ≥ t0, HasDerivAt y (y' t) t)
    (hineq : ∀ t ≥ t0, y' t + a * y t ≤ c) :
    ∀ t ≥ t0, y t ≤ (y t0 - c / a) * Real.exp (-(a * (t - t0))) + c / a := by
  have hneg := firstOrder_lower_envelope (y := fun s => -y s) (y' := fun s => -y' s)
    (a := a) (c := -c) (t0 := t0) ha
    (fun s hs => (hderiv s hs).neg)
    (fun s hs => by linarith [hineq s hs])
  intro t ht
  have h := hneg t ht
  have h1 : -c / a = -(c / a) := neg_div a c
  rw [h1] at h
  linarith

/-- Convex-combination lower bound: for `0 <= w <= 1`, `min x y <= (x - y) * w + y`. -/
private lemma min_le_convex_comb {x y w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    min x y ≤ (x - y) * w + y := by
  have h1 : min x y ≤ x := min_le_left x y
  have h2 : min x y ≤ y := min_le_right x y
  nlinarith

/-- Convex-combination upper bound: for `0 <= w <= 1`, `(x - y) * w + y <= max x y`. -/
private lemma convex_comb_le_max {x y w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (x - y) * w + y ≤ max x y := by
  have h1 : x ≤ max x y := le_max_left x y
  have h2 : y ≤ max x y := le_max_right x y
  nlinarith

/-- Strict range `0 < sigmoid fmax gamma x < fmax`. -/
private lemma sigmoid_bounds {fmax γ : ℝ} (hf : 0 < fmax) (x : ℝ) :
    0 < sigmoid fmax γ x ∧ sigmoid fmax γ x < fmax := by
  unfold sigmoid
  have he : 0 < Real.exp (γ * x) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (γ * x) := by linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ hd]
    nlinarith

/-- Exact logistic derivative of `sigmoid fmax gamma` (Eq. 10). -/
private lemma hasDerivAt_sigmoid {fmax γ : ℝ} (hf : 0 < fmax) (x : ℝ) :
    HasDerivAt (sigmoid fmax γ)
      (γ * sigmoid fmax γ x * (1 - sigmoid fmax γ x / fmax)) x := by
  have hlin : HasDerivAt (fun u => γ * u) γ x := by
    simpa using (hasDerivAt_id x).const_mul γ
  have hexp : HasDerivAt (fun u => Real.exp (γ * u)) (Real.exp (γ * x) * γ) x := by
    simpa [mul_comm] using hlin.exp
  have hnum : HasDerivAt (fun u => fmax * Real.exp (γ * u))
      (fmax * (Real.exp (γ * x) * γ)) x := hexp.const_mul fmax
  have hden : HasDerivAt (fun u => 1 + Real.exp (γ * u))
      (Real.exp (γ * x) * γ) x := by
    simpa using hexp.const_add 1
  have hden_ne : 1 + Real.exp (γ * x) ≠ 0 := by
    have := Real.exp_pos (γ * x); linarith
  have hq := hnum.div hden hden_ne
  exact hq.congr_deriv (by unfold sigmoid; field_simp [hf.ne', hden_ne])

/-- `sigmoid fmax gamma` is strictly increasing for `fmax > 0, gamma > 0`. -/
private lemma strictMono_sigmoid {fmax γ : ℝ} (hf : 0 < fmax) (hγ : 0 < γ) :
    StrictMono (sigmoid fmax γ) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_sigmoid hf x).deriv]
  obtain ⟨hpos, hlt⟩ := sigmoid_bounds hf x
  have h1 : 0 < 1 - sigmoid fmax γ x / fmax := by
    rw [sub_pos, div_lt_one hf]; exact hlt
  positivity

/-- Exact left-inverse identity `sigmoidInv (sigmoid x) = x`. -/
private lemma sigmoidInv_sigmoid {fmax γ : ℝ} (hf : 0 < fmax) (hγ : 0 < γ) (x : ℝ) :
    sigmoidInv fmax γ (sigmoid fmax γ x) = x := by
  unfold sigmoidInv sigmoid
  have he : 0 < Real.exp (γ * x) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (γ * x) := by linarith
  have hrat :
      (fmax * Real.exp (γ * x) / (1 + Real.exp (γ * x))) /
        (fmax - fmax * Real.exp (γ * x) / (1 + Real.exp (γ * x))) = Real.exp (γ * x) := by
    field_simp [hf.ne', hd.ne']
    ring
  rw [hrat, Real.log_exp]
  field_simp [hγ.ne']

/-- Exact right-inverse identity `sigmoid (sigmoidInv y) = y` for `0 < y < fmax`. -/
private lemma sigmoid_sigmoidInv {fmax γ y : ℝ} (hγ : 0 < γ) (hy0 : 0 < y) (hy1 : y < fmax) :
    sigmoid fmax γ (sigmoidInv fmax γ y) = y := by
  unfold sigmoid sigmoidInv
  have hsub : 0 < fmax - y := sub_pos.mpr hy1
  have hq : 0 < y / (fmax - y) := div_pos hy0 hsub
  have hmul : γ * ((1 / γ) * Real.log (y / (fmax - y))) = Real.log (y / (fmax - y)) := by
    field_simp [hγ.ne']
  rw [hmul, Real.exp_log hq]
  have hd : 1 + y / (fmax - y) ≠ 0 := by linarith
  field_simp [hsub.ne', hd]
  ring

/-- Exact derivative of `sigmoidInv fmax gamma` on `(0, fmax)`. -/
private lemma hasDerivAt_sigmoidInv {fmax γ y : ℝ} (hγ : 0 < γ)
    (hy0 : 0 < y) (hy1 : y < fmax) :
    HasDerivAt (sigmoidInv fmax γ) (fmax / (γ * y * (fmax - y))) y := by
  have hsub : 0 < fmax - y := sub_pos.mpr hy1
  have hsub_ne : fmax - y ≠ 0 := hsub.ne'
  have hrat_ne : y / (fmax - y) ≠ 0 := (div_pos hy0 hsub).ne'
  have hden : HasDerivAt (fun u : ℝ => fmax - u) (-1) y :=
    ((hasDerivAt_const y fmax).sub (hasDerivAt_id y)).congr_deriv (by ring)
  have hrat : HasDerivAt (fun u => u / (fmax - u)) (fmax / (fmax - y) ^ 2) y :=
    ((hasDerivAt_id y).div hden hsub_ne).congr_deriv (by dsimp only [id]; field_simp [hsub_ne]; ring)
  have hlog : HasDerivAt (fun u => Real.log (u / (fmax - u)))
      ((fmax / (fmax - y) ^ 2) / (y / (fmax - y))) y := hrat.log hrat_ne
  exact (hlog.const_mul (1 / γ)).congr_deriv (by field_simp [hγ.ne', hy0.ne', hsub_ne])

/-- Exact derivative of the excitatory nullcline `g(sE)` (Eq. 19). -/
private lemma hasDerivAt_nullclineG (p : MeanFieldParams) {sE : ℝ}
    (hs0 : 0 < sE) (hs1 : sE < p.fmax * p.lamE) :
    HasDerivAt (nullclineG p) (nullclineGDeriv p sE) sE := by
  have hdiv0 : 0 < sE / p.lamE := div_pos hs0 p.hlamE
  have hdiv1 : sE / p.lamE < p.fmax := (div_lt_iff₀ p.hlamE).mpr hs1
  have hlin : HasDerivAt (fun u => u / p.lamE) (1 / p.lamE) sE := by
    simpa [one_div] using (hasDerivAt_id sE).div_const p.lamE
  have hcomp := (hasDerivAt_sigmoidInv p.hγ hdiv0 hdiv1).comp sE hlin
  have ha_lin : HasDerivAt (fun u => p.a * u + p.vE) p.a sE := by
    simpa using ((hasDerivAt_id sE).const_mul p.a).add_const p.vE
  have hfull := (ha_lin.sub hcomp).const_mul (1 / p.b)
  have hsub_ne : p.fmax * p.lamE - sE ≠ 0 := (sub_pos.mpr hs1).ne'
  have hsub2_ne : p.fmax - sE / p.lamE ≠ 0 := (sub_pos.mpr hdiv1).ne'
  exact hfull.congr_deriv (by
    unfold nullclineGDeriv
    field_simp [p.hb.ne', p.hγ.ne', p.hlamE.ne', hs0.ne', hsub_ne, hsub2_ne])

/-- Exact derivative of the inhibitory nullcline `h(sI)` (Eq. 20). -/
private lemma hasDerivAt_nullclineH (p : MeanFieldParams) {sI : ℝ}
    (hs0 : 0 < sI) (hs1 : sI < p.fmax * p.lamI) :
    HasDerivAt (nullclineH p) (nullclineHDeriv p sI) sI := by
  have hdiv0 : 0 < sI / p.lamI := div_pos hs0 p.hlamI
  have hdiv1 : sI / p.lamI < p.fmax := (div_lt_iff₀ p.hlamI).mpr hs1
  have hlin : HasDerivAt (fun u => u / p.lamI) (1 / p.lamI) sI := by
    simpa [one_div] using (hasDerivAt_id sI).div_const p.lamI
  have hcomp := (hasDerivAt_sigmoidInv p.hγ hdiv0 hdiv1).comp sI hlin
  have hd_lin : HasDerivAt (fun u => p.d * u - p.vI) p.d sI := by
    simpa using ((hasDerivAt_id sI).const_mul p.d).sub_const p.vI
  have hfull := (hd_lin.add hcomp).const_mul (1 / p.c)
  have hsub_ne : p.fmax * p.lamI - sI ≠ 0 := (sub_pos.mpr hs1).ne'
  have hsub2_ne : p.fmax - sI / p.lamI ≠ 0 := (sub_pos.mpr hdiv1).ne'
  exact hfull.congr_deriv (by
    unfold nullclineHDeriv
    field_simp [p.hc.ne', p.hγ.ne', p.hlamI.ne', hs0.ne', hsub_ne, hsub2_ne])

/-- `nullclineH p` is strictly increasing on `(0, p.fmax * p.lamI)`. -/
private lemma strictMonoOn_nullclineH (p : MeanFieldParams) :
    StrictMonoOn (nullclineH p) (Set.Ioo 0 (p.fmax * p.lamI)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 (p.fmax * p.lamI))
  · exact fun x hx => (hasDerivAt_nullclineH p hx.1 hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo 0 (p.fmax * p.lamI) := interior_subset hx
    rw [(hasDerivAt_nullclineH p hx'.1 hx'.2).deriv]
    unfold nullclineHDeriv
    have hsub : 0 < p.fmax * p.lamI - x := sub_pos.mpr hx'.2
    have hterm : 0 < p.fmax * p.lamI / (p.γ * x * (p.fmax * p.lamI - x)) := by
      have hnum : 0 < p.fmax * p.lamI := mul_pos p.hfmax p.hlamI
      have hden : 0 < p.γ * x * (p.fmax * p.lamI - x) := by
        exact mul_pos (mul_pos p.hγ hx'.1) hsub
      exact div_pos hnum hden
    have hc : 0 < 1 / p.c := one_div_pos.mpr p.hc
    have hsum : 0 < p.d + p.fmax * p.lamI / (p.γ * x * (p.fmax * p.lamI - x)) := by
      linarith [p.hd]
    exact mul_pos hc hsum

/-- Elementary 5th-order Taylor lower bound on `exp x` for `x >= 0`:
    `1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 <= exp x`. -/
private lemma taylor5_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 ≤ Real.exp x := by
  have step : ∀ (f g : ℝ → ℝ),
      (∀ t ≥ 0, HasDerivAt f (g t) t) → (0 ≤ f 0) → (∀ t ≥ 0, 0 ≤ g t) →
      ∀ t ≥ 0, 0 ≤ f t := by
    intro f g hdf hf0 hg0 t ht
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s hs => (hdf s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hdf s (interior_subset hs)).deriv]
        exact hg0 s (interior_subset hs)
    exact le_trans hf0 (hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht)
  have h1 : ∀ t ≥ 0, 0 ≤ Real.exp t - (1 + t) := fun t _ => by
    linarith [Real.add_one_le_exp t]
  have h2 : ∀ t ≥ 0, 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2) :=
    step _ (fun t => Real.exp t - (1 + t))
      (fun t _ => ((Real.hasDerivAt_exp t).sub
        (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by ring))
      (by norm_num) h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6) :=
    step _ (fun t => Real.exp t - (1 + t + t ^ 2 / 2))
      (fun t _ => ((Real.hasDerivAt_exp t).sub
        ((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      (by norm_num) h2
  have h4 : ∀ t ≥ 0, 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24) :=
    step _ (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
      (fun t _ => ((Real.hasDerivAt_exp t).sub
        (((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24))).congr_deriv (by ring))
      (by norm_num) h3
  have h5 : ∀ t ≥ 0, 0 ≤ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) :=
    step _ (fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24))
      (fun t _ => ((Real.hasDerivAt_exp t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).add
          ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv (by ring))
      (by norm_num) h4
  linarith [h5 x hx]

/-- Elementary 5th-order alternating Taylor lower bound on `exp(-x)` for `x >= 0`:
    `1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 <= exp(-x)`. -/
private lemma taylor5_le_exp_neg {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) := by
  have step : ∀ (f g : ℝ → ℝ),
      (∀ t ≥ 0, HasDerivAt f (g t) t) → (0 ≤ f 0) → (∀ t ≥ 0, 0 ≤ g t) →
      ∀ t ≥ 0, 0 ≤ f t := by
    intro f g hdf hf0 hg0 t ht
    have hmono : MonotoneOn f (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun s hs => (hdf s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hdf s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hdf s (interior_subset hs)).deriv]
        exact hg0 s (interior_subset hs)
    exact le_trans hf0 (hmono (Set.mem_Ici.mpr (le_refl 0)) ht ht)
  have hexp_neg : ∀ t : ℝ, HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
    intro t
    have h := (hasDerivAt_id t).neg.exp
    simpa [mul_comm] using h
  have h1 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t) := fun t _ => by
    linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) :=
    step _ (fun t => Real.exp (-t) - (1 - t))
      (fun t _ => (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub (hexp_neg t))).congr_deriv (by ring))
      (by norm_num) h1
  have h3 : ∀ t ≥ 0, 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    step _ (fun t => (1 - t + t ^ 2 / 2) - Real.exp (-t))
      (fun t _ => ((hexp_neg t).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      (by norm_num) h2
  have h4 : ∀ t ≥ 0, 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    step _ (fun t => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t _ => ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hexp_neg t)).congr_deriv (by ring))
      (by norm_num) h3
  have h5 : ∀ t ≥ 0,
      0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    step _ (fun t => (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t))
      (fun t _ => ((hexp_neg t).sub
        ((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub
          ((hasDerivAt_pow 5 t).div_const 120))).congr_deriv (by ring))
      (by norm_num) h4
  linarith [h5 x hx]

/-- Upper bound `exp x <= 1 / p5(-x)` when `x >= 0` and `p5(-x) > 0`. -/
private lemma exp_le_inv_taylor5 {x : ℝ} (hx : 0 ≤ x)
    (hpos : 0 < 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120) :
    Real.exp x ≤ (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)⁻¹ := by
  have h := taylor5_le_exp_neg hx
  rw [Real.exp_neg] at h
  have h1 : (Real.exp x)⁻¹ * Real.exp x = 1 := inv_mul_cancel₀ (Real.exp_pos x).ne'
  rw [le_inv_comm₀ (Real.exp_pos x) hpos]
  exact h

/-- Helper to prove `a < Real.log r` from `0 < r` and `Real.exp a < r`. -/
private lemma lt_log_of_exp_lt {a r : ℝ} (hr : 0 < r) (h : Real.exp a < r) :
    a < Real.log r := by
  rw [Real.lt_log_iff_exp_lt hr]; exact h

/-- Helper to prove `Real.log r < b` from `0 < r` and `r < Real.exp b`. -/
private lemma log_lt_of_lt_exp {r b : ℝ} (hr : 0 < r) (h : r < Real.exp b) :
    Real.log r < b := by
  rw [Real.log_lt_iff_lt_exp hr]; exact h

/-! ### Suite 1: Sigmoidal Activation & Positive Invariance / Global Attractivity of `M` -/

/-- **Theorem Suite 1 (Eqs. 10-14, Propositions 1-2)**:
    Complete analytical characterization of the sigmoidal firing-rate function (strict range,
    midpoint, involution symmetry, exact inverse, exact logistic derivative with peak slope
    `gamma * f_max / 4`), strict inward Nagumo boundary inequalities on all four edges of
    `M = [0, f_max * lamE] x [0, f_max * lamI]`, exact trajectory-level Propositions 1 and 2,
    and global exponential attractivity envelopes for any `C^1` solution of Eqs. (11)-(12). -/
theorem solution_sigmoid_and_invariant_box (p : MeanFieldParams) :
    (∀ x : ℝ, 0 < sigmoid p.fmax p.γ x ∧ sigmoid p.fmax p.γ x < p.fmax) ∧
    sigmoid p.fmax p.γ 0 = p.fmax / 2 ∧
    (∀ x : ℝ, sigmoid p.fmax p.γ (-x) = p.fmax - sigmoid p.fmax p.γ x) ∧
    (∀ x : ℝ, sigmoidInv p.fmax p.γ (sigmoid p.fmax p.γ x) = x) ∧
    (∀ y : ℝ, 0 < y → y < p.fmax → sigmoid p.fmax p.γ (sigmoidInv p.fmax p.γ y) = y) ∧
    StrictMono (sigmoid p.fmax p.γ) ∧
    (∀ x : ℝ, HasDerivAt (sigmoid p.fmax p.γ)
        (p.γ * sigmoid p.fmax p.γ x * (1 - sigmoid p.fmax p.γ x / p.fmax)) x ∧
      0 < p.γ * sigmoid p.fmax p.γ x * (1 - sigmoid p.fmax p.γ x / p.fmax) ∧
      p.γ * sigmoid p.fmax p.γ x * (1 - sigmoid p.fmax p.γ x / p.fmax) ≤ p.γ * p.fmax / 4) ∧
    (∀ sI : ℝ, 0 < fBar1 p 0 sI ∧ fBar1 p (p.fmax * p.lamE) sI < 0) ∧
    (∀ sE : ℝ, 0 < fBar2 p sE 0 ∧ fBar2 p sE (p.fmax * p.lamI) < 0) ∧
    (∀ (sE sI : ℝ → ℝ),
      (∀ t ≥ 0, HasDerivAt sE (fBar1 p (sE t) (sI t)) t) →
      (∀ t ≥ 0, HasDerivAt sI (fBar2 p (sE t) (sI t)) t) →
      (∀ t ≥ 0,
        sE 0 * Real.exp (-(t / p.lamE)) ≤ sE t ∧
        sE t ≤ (sE 0 - p.fmax * p.lamE) * Real.exp (-(t / p.lamE)) + p.fmax * p.lamE ∧
        sI 0 * Real.exp (-(t / p.lamI)) ≤ sI t ∧
        sI t ≤ (sI 0 - p.fmax * p.lamI) * Real.exp (-(t / p.lamI)) + p.fmax * p.lamI) ∧
      (0 ≤ sE 0 → 0 ≤ sI 0 → ∀ t ≥ 0, 0 ≤ sE t ∧ 0 ≤ sI t) ∧
      (InBoxM p (sE 0) (sI 0) → ∀ t ≥ 0, InBoxM p (sE t) (sI t))) := by
  refine ⟨fun x => sigmoid_bounds p.hfmax x, ?_, ?_,
    fun x => sigmoidInv_sigmoid p.hfmax p.hγ x,
    fun y hy0 hy1 => sigmoid_sigmoidInv p.hγ hy0 hy1,
    strictMono_sigmoid p.hfmax p.hγ, ?_, ?_, ?_, ?_⟩
  · unfold sigmoid; norm_num
  · intro x
    unfold sigmoid
    have he : 0 < Real.exp (p.γ * x) := Real.exp_pos _
    have h1 : 1 + Real.exp (p.γ * x) ≠ 0 := by linarith
    have hneg : Real.exp (p.γ * (-x)) = (Real.exp (p.γ * x))⁻¹ := by
      rw [mul_neg, Real.exp_neg]
    rw [hneg]
    have h2 : 1 + (Real.exp (p.γ * x))⁻¹ ≠ 0 := by positivity
    field_simp [he.ne', h1, h2]
    ring
  · intro x
    refine ⟨hasDerivAt_sigmoid p.hfmax x, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := sigmoid_bounds p.hfmax x
      have hsub : 0 < 1 - sigmoid p.fmax p.γ x / p.fmax := by
        rw [sub_pos, div_lt_one p.hfmax]; exact h1
      exact mul_pos (mul_pos p.hγ h0) hsub
    · set y := sigmoid p.fmax p.γ x
      have hsq : 0 ≤ (y - p.fmax / 2) ^ 2 := sq_nonneg _
      have hquad : y * (1 - y / p.fmax) ≤ p.fmax / 4 := by
        have hrew : p.fmax / 4 - y * (1 - y / p.fmax) = (y - p.fmax / 2) ^ 2 / p.fmax := by
          field_simp [p.hfmax.ne']; ring
        have hnn : 0 ≤ (y - p.fmax / 2) ^ 2 / p.fmax := div_nonneg hsq p.hfmax.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left hquad p.hγ.le
      linarith
  · intro sI
    unfold fBar1
    obtain ⟨h0, _⟩ := sigmoid_bounds (γ := p.γ) p.hfmax (p.a * 0 - p.b * sI + p.vE)
    obtain ⟨_, h2⟩ := sigmoid_bounds (γ := p.γ) p.hfmax (p.a * (p.fmax * p.lamE) - p.b * sI + p.vE)
    constructor
    · rw [zero_div, sub_zero]; exact h0
    · have hcancel : p.fmax * p.lamE / p.lamE = p.fmax := mul_div_cancel_right₀ p.fmax p.hlamE.ne'
      linarith
  · intro sE
    unfold fBar2
    obtain ⟨h0, _⟩ := sigmoid_bounds (γ := p.γ) p.hfmax (p.c * sE - p.d * 0 + p.vI)
    obtain ⟨_, h2⟩ := sigmoid_bounds (γ := p.γ) p.hfmax (p.c * sE - p.d * (p.fmax * p.lamI) + p.vI)
    constructor
    · rw [zero_div, sub_zero]; exact h0
    · have hcancel : p.fmax * p.lamI / p.lamI = p.fmax := mul_div_cancel_right₀ p.fmax p.hlamI.ne'
      linarith
  · intro sE sI hdE hdI
    have hinvE : 0 < 1 / p.lamE := one_div_pos.mpr p.hlamE
    have hinvI : 0 < 1 / p.lamI := one_div_pos.mpr p.hlamI
    have hloE := firstOrder_lower_envelope (y := sE) (y' := fun t => fBar1 p (sE t) (sI t))
      (a := 1 / p.lamE) (c := 0) (t0 := 0) hinvE hdE (fun t _ => by
        unfold fBar1
        obtain ⟨h0, _⟩ := sigmoid_bounds p.hfmax (p.a * sE t - p.b * sI t + p.vE)
        have : 1 / p.lamE * sE t = sE t / p.lamE := by ring
        linarith)
    have hhiE := firstOrder_upper_envelope (y := sE) (y' := fun t => fBar1 p (sE t) (sI t))
      (a := 1 / p.lamE) (c := p.fmax) (t0 := 0) hinvE hdE (fun t _ => by
        unfold fBar1
        obtain ⟨_, h1⟩ := sigmoid_bounds p.hfmax (p.a * sE t - p.b * sI t + p.vE)
        have : 1 / p.lamE * sE t = sE t / p.lamE := by ring
        linarith)
    have hloI := firstOrder_lower_envelope (y := sI) (y' := fun t => fBar2 p (sE t) (sI t))
      (a := 1 / p.lamI) (c := 0) (t0 := 0) hinvI hdI (fun t _ => by
        unfold fBar2
        obtain ⟨h0, _⟩ := sigmoid_bounds p.hfmax (p.c * sE t - p.d * sI t + p.vI)
        have : 1 / p.lamI * sI t = sI t / p.lamI := by ring
        linarith)
    have hhiI := firstOrder_upper_envelope (y := sI) (y' := fun t => fBar2 p (sE t) (sI t))
      (a := 1 / p.lamI) (c := p.fmax) (t0 := 0) hinvI hdI (fun t _ => by
        unfold fBar2
        obtain ⟨_, h1⟩ := sigmoid_bounds p.hfmax (p.c * sE t - p.d * sI t + p.vI)
        have : 1 / p.lamI * sI t = sI t / p.lamI := by ring
        linarith)
    have henv : ∀ t ≥ 0,
        sE 0 * Real.exp (-(t / p.lamE)) ≤ sE t ∧
        sE t ≤ (sE 0 - p.fmax * p.lamE) * Real.exp (-(t / p.lamE)) + p.fmax * p.lamE ∧
        sI 0 * Real.exp (-(t / p.lamI)) ≤ sI t ∧
        sI t ≤ (sI 0 - p.fmax * p.lamI) * Real.exp (-(t / p.lamI)) + p.fmax * p.lamI := by
      intro t ht
      have hE1 := hloE t ht
      have hE2 := hhiE t ht
      have hI1 := hloI t ht
      have hI2 := hhiI t ht
      have hrewE : -(1 / p.lamE * (t - 0)) = -(t / p.lamE) := by ring
      have hrewI : -(1 / p.lamI * (t - 0)) = -(t / p.lamI) := by ring
      have hdivE : p.fmax / (1 / p.lamE) = p.fmax * p.lamE := by field_simp [p.hlamE.ne']
      have hdivI : p.fmax / (1 / p.lamI) = p.fmax * p.lamI := by field_simp [p.hlamI.ne']
      rw [zero_div, sub_zero, add_zero, hrewE] at hE1
      rw [hdivE, hrewE] at hE2
      rw [zero_div, sub_zero, add_zero, hrewI] at hI1
      rw [hdivI, hrewI] at hI2
      exact ⟨hE1, hE2, hI1, hI2⟩
    refine ⟨henv, ?_, ?_⟩
    · intro hE0 hI0 t ht
      obtain ⟨h1, _, h3, _⟩ := henv t ht
      exact ⟨le_trans (mul_nonneg hE0 (Real.exp_pos _).le) h1,
        le_trans (mul_nonneg hI0 (Real.exp_pos _).le) h3⟩
    · intro hbox t ht
      obtain ⟨hE0, hE1, hI0, hI1⟩ := hbox
      obtain ⟨lE, uE, lI, uI⟩ := henv t ht
      have hwE : 0 ≤ Real.exp (-(t / p.lamE)) := (Real.exp_pos _).le
      have hwI : 0 ≤ Real.exp (-(t / p.lamI)) := (Real.exp_pos _).le
      refine ⟨le_trans (mul_nonneg hE0 hwE) lE, ?_, le_trans (mul_nonneg hI0 hwI) lI, ?_⟩
      · have : (sE 0 - p.fmax * p.lamE) * Real.exp (-(t / p.lamE)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hE1) hwE
        linarith
      · have : (sI 0 - p.fmax * p.lamI) * Real.exp (-(t / p.lamI)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hI1) hwI
        linarith

/-! ### Suite 2: Nullclines, Proposition 3, Jacobian-Slope Identity, Bendixson-Dulac & Erratum 1 -/

/-- Equivalence between mean-field equilibria (Eqs. 15-16) and interior nullcline
    intersections (Eqs. 17-18). -/
private lemma isMeanFieldEq_iff_nullclines (p : MeanFieldParams) (sE sI : ℝ) :
    IsMeanFieldEq p sE sI ↔
      0 < sE ∧ sE < p.fmax * p.lamE ∧ 0 < sI ∧ sI < p.fmax * p.lamI ∧
      sI = nullclineG p sE ∧ sE = nullclineH p sI := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold fBar1 at h1; unfold fBar2 at h2
    have hE_eq : sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE) = sE / p.lamE := by linarith
    have hI_eq : sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI) = sI / p.lamI := by linarith
    obtain ⟨hE0, hE1⟩ := sigmoid_bounds p.hfmax (p.a * sE - p.b * sI + p.vE)
    obtain ⟨hI0, hI1⟩ := sigmoid_bounds p.hfmax (p.c * sE - p.d * sI + p.vI)
    rw [hE_eq] at hE0 hE1
    rw [hI_eq] at hI0 hI1
    have hsE0 : 0 < sE := by
      have := mul_pos hE0 p.hlamE
      rwa [div_mul_cancel₀ _ p.hlamE.ne'] at this
    have hsE1 : sE < p.fmax * p.lamE := (div_lt_iff₀ p.hlamE).mp hE1
    have hsI0 : 0 < sI := by
      have := mul_pos hI0 p.hlamI
      rwa [div_mul_cancel₀ _ p.hlamI.ne'] at this
    have hsI1 : sI < p.fmax * p.lamI := (div_lt_iff₀ p.hlamI).mp hI1
    have hg : sI = nullclineG p sE := by
      have hinv := congrArg (sigmoidInv p.fmax p.γ) hE_eq
      rw [sigmoidInv_sigmoid p.hfmax p.hγ] at hinv
      unfold nullclineG
      rw [← hinv]
      field_simp [p.hb.ne']
      ring
    have hh : sE = nullclineH p sI := by
      have hinv := congrArg (sigmoidInv p.fmax p.γ) hI_eq
      rw [sigmoidInv_sigmoid p.hfmax p.hγ] at hinv
      unfold nullclineH
      rw [← hinv]
      field_simp [p.hc.ne']
      ring
    exact ⟨hsE0, hsE1, hsI0, hsI1, hg, hh⟩
  · rintro ⟨hsE0, hsE1, hsI0, hsI1, hg, hh⟩
    unfold IsMeanFieldEq fBar1 fBar2
    constructor
    · have hu : p.a * sE - p.b * sI + p.vE = sigmoidInv p.fmax p.γ (sE / p.lamE) := by
        rw [hg]; unfold nullclineG; field_simp [p.hb.ne']; ring
      rw [hu, sigmoid_sigmoidInv p.hγ (div_pos hsE0 p.hlamE) ((div_lt_iff₀ p.hlamE).mpr hsE1)]
      ring
    · have hu : p.c * sE - p.d * sI + p.vI = sigmoidInv p.fmax p.γ (sI / p.lamI) := by
        rw [hh]; unfold nullclineH; field_simp [p.hc.ne']; ring
      rw [hu, sigmoid_sigmoidInv p.hγ (div_pos hsI0 p.hlamI) ((div_lt_iff₀ p.hlamI).mpr hsI1)]
      ring

/-- **Theorem Suite 2 (Eqs. 15-24, Proposition 3, Theorem 1 & Published Erratum 1)**:
    Proves:
    (1) exact equivalence between equilibria and strict-interior nullcline intersections;
    (2) exact nullcline derivatives `g'` (Eq. 19) and `h'` (Eq. 20) with sharp minimum slope
        `h'(sI) >= (1/c)(d + 4 / (gamma f_max lamI)) > 0`;
    (3) in the monotone regime `a <= 4 / (gamma f_max lamE)`: `g' <= 0` everywhere,
        unconditional equilibrium uniqueness, and global Bendixson-Dulac negative divergence
        `div f_bar <= -1/lamI < 0` on all of `R^2` (precluding any limit cycle);
    (4) in the S-shaped regime `a > 4 / (gamma f_max lamE)`: exact critical points
        `S^E_min, S^E_max` (Eqs. 22-23), maximum slope `(1/b)(a - 4 / (gamma f_max lamE))`,
        and exact Eq. (24) nullcline height difference;
    (5) exact Jacobian determinant-slope identity
        `det J = (-J_12)(-J_22)((h')^{-1} - g')`, yielding `det J > 0` whenever
        `g'(sE) < (h'(sI))^{-1}`;
    (6) **Published Erratum 1 (Proposition 3 Proof)**: exact equivalence of Proposition 3's
        slope-dominance condition with `4 / (c gamma f_max lamI) < prop3SlopeRHS p`, and
        proof that the verbatim formula in Proposition 3's proof (`prop3ProofPrintedRHS p`,
        omitting `f_max` in `a gamma lamE - 4`) disagrees with `prop3SlopeRHS p` whenever
        `f_max != 1` (and becomes singular at `witnessErratum1`). -/
theorem solution_nullclines_unique_equilibrium_and_prop3_erratum1 (p : MeanFieldParams) :
    (∀ sE sI : ℝ, IsMeanFieldEq p sE sI ↔
      0 < sE ∧ sE < p.fmax * p.lamE ∧ 0 < sI ∧ sI < p.fmax * p.lamI ∧
      sI = nullclineG p sE ∧ sE = nullclineH p sI) ∧
    (∀ sE : ℝ, 0 < sE → sE < p.fmax * p.lamE →
      HasDerivAt (nullclineG p) (nullclineGDeriv p sE) sE ∧
      nullclineGDeriv p sE ≤ (1 / p.b) * (p.a - 4 / (p.γ * p.fmax * p.lamE))) ∧
    (∀ sI : ℝ, 0 < sI → sI < p.fmax * p.lamI →
      HasDerivAt (nullclineH p) (nullclineHDeriv p sI) sI ∧
      (1 / p.c) * (p.d + 4 / (p.γ * p.fmax * p.lamI)) ≤ nullclineHDeriv p sI) ∧
    (p.a ≤ 4 / (p.γ * p.fmax * p.lamE) →
      (∀ sE sI : ℝ, vectorFieldDiv p sE sI ≤ -(1 / p.lamI)) ∧
      (∀ sE1 sI1 sE2 sI2 : ℝ,
        IsMeanFieldEq p sE1 sI1 → IsMeanFieldEq p sE2 sI2 → sE1 = sE2 ∧ sI1 = sI2)) ∧
    (4 / (p.γ * p.fmax * p.lamE) < p.a →
      let M := p.fmax * p.lamE
      let D := Real.sqrt (M ^ 2 - 4 * M / (p.a * p.γ))
      0 < sEMinCrit p ∧ sEMinCrit p < sEMaxCrit p ∧ sEMaxCrit p < M ∧
      sEMinCrit p + sEMaxCrit p = M ∧
      sEMinCrit p * sEMaxCrit p = M / (p.a * p.γ) ∧
      nullclineGDeriv p (sEMinCrit p) = 0 ∧
      nullclineGDeriv p (sEMaxCrit p) = 0 ∧
      nullclineG p (sEMaxCrit p) - nullclineG p (sEMinCrit p) =
        (1 / p.b) * (p.a * D - (2 / p.γ) *
          Real.log (p.a * p.γ * (M + D) ^ 2 / (4 * M)))) ∧
    (∀ sE sI : ℝ, 0 < sE → sE < p.fmax * p.lamE → 0 < sI → sI < p.fmax * p.lamI →
      jac12 p sE < 0 ∧ 0 < jac21 p sI ∧ jac22 p sI < 0 ∧
      jacDet p sE sI = (-jac12 p sE) * (-jac22 p sI) *
        ((nullclineHDeriv p sI)⁻¹ - nullclineGDeriv p sE)) ∧
    (4 / (p.γ * p.fmax * p.lamE) < p.a →
      ((1 / p.b) * (p.a - 4 / (p.γ * p.fmax * p.lamE)) <
          ((1 / p.c) * (p.d + 4 / (p.γ * p.fmax * p.lamI)))⁻¹ ↔
        4 / (p.c * p.γ * p.fmax * p.lamI) < prop3SlopeRHS p) ∧
      (p.fmax ≠ 1 → p.a * p.γ * p.lamE ≠ 4 →
        prop3ProofPrintedRHS p ≠ prop3SlopeRHS p)) := by
  refine ⟨isMeanFieldEq_iff_nullclines p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sE hs0 hs1
    refine ⟨hasDerivAt_nullclineG p hs0 hs1, ?_⟩
    unfold nullclineGDeriv
    have hprod_pos : 0 < sE * (p.fmax * p.lamE - sE) := mul_pos hs0 (sub_pos.mpr hs1)
    have hprod_le : sE * (p.fmax * p.lamE - sE) ≤ (p.fmax * p.lamE) ^ 2 / 4 := by
      nlinarith [sq_nonneg (sE - p.fmax * p.lamE / 2)]
    have hden_pos : 0 < p.γ * sE * (p.fmax * p.lamE - sE) := by
      have : p.γ * sE * (p.fmax * p.lamE - sE) = p.γ * (sE * (p.fmax * p.lamE - sE)) := by ring
      rw [this]; exact mul_pos p.hγ hprod_pos
    have hden_le : p.γ * sE * (p.fmax * p.lamE - sE) ≤ p.γ * ((p.fmax * p.lamE) ^ 2 / 4) := by
      have : p.γ * sE * (p.fmax * p.lamE - sE) = p.γ * (sE * (p.fmax * p.lamE - sE)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hprod_le p.hγ.le
    have hfrac : 4 / (p.γ * p.fmax * p.lamE) ≤
        p.fmax * p.lamE / (p.γ * sE * (p.fmax * p.lamE - sE)) := by
      have hM : 0 < p.fmax * p.lamE := mul_pos p.hfmax p.hlamE
      have h1 : p.fmax * p.lamE / (p.γ * ((p.fmax * p.lamE) ^ 2 / 4)) =
          4 / (p.γ * p.fmax * p.lamE) := by
        field_simp [p.hγ.ne', p.hfmax.ne', p.hlamE.ne']
      rw [← h1]
      exact div_le_div_of_nonneg_left hM.le hden_pos hden_le
    have hb : 0 ≤ 1 / p.b := (one_div_pos.mpr p.hb).le
    nlinarith
  · intro sI hs0 hs1
    refine ⟨hasDerivAt_nullclineH p hs0 hs1, ?_⟩
    unfold nullclineHDeriv
    have hprod_pos : 0 < sI * (p.fmax * p.lamI - sI) := mul_pos hs0 (sub_pos.mpr hs1)
    have hprod_le : sI * (p.fmax * p.lamI - sI) ≤ (p.fmax * p.lamI) ^ 2 / 4 := by
      nlinarith [sq_nonneg (sI - p.fmax * p.lamI / 2)]
    have hden_pos : 0 < p.γ * sI * (p.fmax * p.lamI - sI) := by
      have : p.γ * sI * (p.fmax * p.lamI - sI) = p.γ * (sI * (p.fmax * p.lamI - sI)) := by ring
      rw [this]; exact mul_pos p.hγ hprod_pos
    have hden_le : p.γ * sI * (p.fmax * p.lamI - sI) ≤ p.γ * ((p.fmax * p.lamI) ^ 2 / 4) := by
      have : p.γ * sI * (p.fmax * p.lamI - sI) = p.γ * (sI * (p.fmax * p.lamI - sI)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hprod_le p.hγ.le
    have hfrac : 4 / (p.γ * p.fmax * p.lamI) ≤
        p.fmax * p.lamI / (p.γ * sI * (p.fmax * p.lamI - sI)) := by
      have hM : 0 < p.fmax * p.lamI := mul_pos p.hfmax p.hlamI
      have h1 : p.fmax * p.lamI / (p.γ * ((p.fmax * p.lamI) ^ 2 / 4)) =
          4 / (p.γ * p.fmax * p.lamI) := by
        field_simp [p.hγ.ne', p.hfmax.ne', p.hlamI.ne']
      rw [← h1]
      exact div_le_div_of_nonneg_left hM.le hden_pos hden_le
    have hc : 0 ≤ 1 / p.c := (one_div_pos.mpr p.hc).le
    nlinarith
  · intro ha_le
    constructor
    · intro sE sI
      unfold vectorFieldDiv
      dsimp only
      set yE := sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE)
      set yI := sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI)
      have hE_quad : yE * (1 - yE / p.fmax) ≤ p.fmax / 4 := by
        have hrew : p.fmax / 4 - yE * (1 - yE / p.fmax) = (yE - p.fmax / 2) ^ 2 / p.fmax := by
          field_simp [p.hfmax.ne']; ring
        have hnn : 0 ≤ (yE - p.fmax / 2) ^ 2 / p.fmax := div_nonneg (sq_nonneg _) p.hfmax.le
        linarith
      obtain ⟨hI0, hI1⟩ := sigmoid_bounds p.hfmax (p.c * sE - p.d * sI + p.vI)
      have hI_nonneg : 0 ≤ p.d * p.γ * yI * (1 - yI / p.fmax) := by
        have hsub : 0 ≤ 1 - yI / p.fmax := by
          rw [sub_nonneg, div_le_one p.hfmax]; exact hI1.le
        have h1 : 0 ≤ p.d * p.γ * yI := mul_nonneg (mul_nonneg p.hd p.hγ.le) hI0.le
        exact mul_nonneg h1 hsub
      have hE_term : p.a * p.γ * yE * (1 - yE / p.fmax) ≤ 1 / p.lamE := by
        have h1 : p.a * p.γ * yE * (1 - yE / p.fmax) =
            (p.a * p.γ) * (yE * (1 - yE / p.fmax)) := by ring
        rw [h1]
        have h2 : (p.a * p.γ) * (yE * (1 - yE / p.fmax)) ≤ (p.a * p.γ) * (p.fmax / 4) :=
          mul_le_mul_of_nonneg_left hE_quad (mul_nonneg p.ha p.hγ.le)
        have h3 : (p.a * p.γ) * (p.fmax / 4) ≤ 1 / p.lamE := by
          have hden : 0 < p.γ * p.fmax * p.lamE := mul_pos (mul_pos p.hγ p.hfmax) p.hlamE
          have hmul := (le_div_iff₀ hden).mp ha_le
          rw [le_div_iff₀ p.hlamE]
          linarith
        exact le_trans h2 h3
      linarith
    · intro sE1 sI1 sE2 sI2 heq1 heq2
      rw [isMeanFieldEq_iff_nullclines] at heq1 heq2
      obtain ⟨hE10, hE11, hI10, hI11, hg1, hh1⟩ := heq1
      obtain ⟨hE20, hE21, hI20, hI21, hg2, hh2⟩ := heq2
      have hanti : AntitoneOn (nullclineG p) (Set.Ioo 0 (p.fmax * p.lamE)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 (p.fmax * p.lamE))
        · exact fun x hx => (hasDerivAt_nullclineG p hx.1 hx.2).continuousAt.continuousWithinAt
        · exact fun x hx =>
            (hasDerivAt_nullclineG p (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' : x ∈ Set.Ioo 0 (p.fmax * p.lamE) := interior_subset hx
          rw [(hasDerivAt_nullclineG p hx'.1 hx'.2).deriv]
          have hprod_pos : 0 < x * (p.fmax * p.lamE - x) := mul_pos hx'.1 (sub_pos.mpr hx'.2)
          have hprod_le : x * (p.fmax * p.lamE - x) ≤ (p.fmax * p.lamE) ^ 2 / 4 := by
            nlinarith [sq_nonneg (x - p.fmax * p.lamE / 2)]
          have hden_pos : 0 < p.γ * x * (p.fmax * p.lamE - x) := by
            have : p.γ * x * (p.fmax * p.lamE - x) = p.γ * (x * (p.fmax * p.lamE - x)) := by ring
            rw [this]; exact mul_pos p.hγ hprod_pos
          have hden_le : p.γ * x * (p.fmax * p.lamE - x) ≤ p.γ * ((p.fmax * p.lamE) ^ 2 / 4) := by
            have : p.γ * x * (p.fmax * p.lamE - x) = p.γ * (x * (p.fmax * p.lamE - x)) := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hprod_le p.hγ.le
          have hfrac : 4 / (p.γ * p.fmax * p.lamE) ≤
              p.fmax * p.lamE / (p.γ * x * (p.fmax * p.lamE - x)) := by
            have hM : 0 < p.fmax * p.lamE := mul_pos p.hfmax p.hlamE
            have h1 : p.fmax * p.lamE / (p.γ * ((p.fmax * p.lamE) ^ 2 / 4)) =
                4 / (p.γ * p.fmax * p.lamE) := by
              field_simp [p.hγ.ne', p.hfmax.ne', p.hlamE.ne']
            rw [← h1]
            exact div_le_div_of_nonneg_left hM.le hden_pos hden_le
          unfold nullclineGDeriv
          have hb : 0 ≤ 1 / p.b := (one_div_pos.mpr p.hb).le
          nlinarith
      have hI_eq : sI1 = sI2 := by
        rcases lt_trichotomy sI1 sI2 with hlt | heq | hgt
        · have hElt : sE1 < sE2 := by
            rw [hh1, hh2]
            exact strictMonoOn_nullclineH p ⟨hI10, hI11⟩ ⟨hI20, hI21⟩ hlt
          have hIge : sI2 ≤ sI1 := by
            rw [hg1, hg2]
            exact hanti ⟨hE10, hE11⟩ ⟨hE20, hE21⟩ hElt.le
          linarith
        · exact heq
        · have hEgt : sE2 < sE1 := by
            rw [hh1, hh2]
            exact strictMonoOn_nullclineH p ⟨hI20, hI21⟩ ⟨hI10, hI11⟩ hgt
          have hIle : sI1 ≤ sI2 := by
            rw [hg1, hg2]
            exact hanti ⟨hE20, hE21⟩ ⟨hE10, hE11⟩ hEgt.le
          linarith
      refine ⟨?_, hI_eq⟩
      rw [hh1, hh2, hI_eq]
  · intro ha_gt
    dsimp only
    set M := p.fmax * p.lamE
    have hM : 0 < M := mul_pos p.hfmax p.hlamE
    have ha_pos : 0 < p.a := lt_trans
      (div_pos (by norm_num : (0 : ℝ) < 4) (mul_pos (mul_pos p.hγ p.hfmax) p.hlamE)) ha_gt
    have hdisc_pos : 0 < M ^ 2 - 4 * M / (p.a * p.γ) := by
      have h1 : 4 / (p.γ * M) < p.a := by simpa [M, mul_assoc] using ha_gt
      have h2 : 4 < p.a * (p.γ * M) := (div_lt_iff₀ (mul_pos p.hγ hM)).mp h1
      rw [sub_pos, div_lt_iff₀ (mul_pos ha_pos p.hγ)]
      nlinarith
    set D := Real.sqrt (M ^ 2 - 4 * M / (p.a * p.γ))
    have hD_pos : 0 < D := Real.sqrt_pos.mpr hdisc_pos
    have hD_sq : D ^ 2 = M ^ 2 - 4 * M / (p.a * p.γ) := Real.sq_sqrt hdisc_pos.le
    have hD_lt : D < M := by
      have hlt : M ^ 2 - 4 * M / (p.a * p.γ) < M ^ 2 := by
        have : 0 < 4 * M / (p.a * p.γ) := div_pos (by linarith) (mul_pos ha_pos p.hγ)
        linarith
      have hsq : D ^ 2 < M ^ 2 := by linarith
      nlinarith
    have hcrit_min : sEMinCrit p = (M - D) / 2 := by
      unfold sEMinCrit; dsimp only [M, D]; rw [mul_assoc 4 p.fmax p.lamE]
    have hcrit_max : sEMaxCrit p = (M + D) / 2 := by
      unfold sEMaxCrit; dsimp only [M, D]; rw [mul_assoc 4 p.fmax p.lamE]
    have hmin_pos : 0 < sEMinCrit p := by rw [hcrit_min]; linarith
    have hmin_lt_max : sEMinCrit p < sEMaxCrit p := by rw [hcrit_min, hcrit_max]; linarith
    have hmax_lt_M : sEMaxCrit p < M := by rw [hcrit_max]; linarith
    have hsum : sEMinCrit p + sEMaxCrit p = M := by rw [hcrit_min, hcrit_max]; ring
    have hprod : sEMinCrit p * sEMaxCrit p = M / (p.a * p.γ) := by
      rw [hcrit_min, hcrit_max]
      have : (M - D) / 2 * ((M + D) / 2) = (M ^ 2 - D ^ 2) / 4 := by ring
      rw [this, hD_sq]
      field_simp [ha_pos.ne', p.hγ.ne']
      ring
    have hderiv_zero : ∀ s : ℝ, s * (M - s) = M / (p.a * p.γ) → nullclineGDeriv p s = 0 := by
      intro s hs
      unfold nullclineGDeriv
      have hden : p.γ * s * (M - s) = M / p.a := by
        have : p.γ * s * (M - s) = p.γ * (s * (M - s)) := by ring
        rw [this, hs]
        field_simp [ha_pos.ne', p.hγ.ne']
      change (1 / p.b) * (p.a - M / (p.γ * s * (M - s))) = 0
      rw [hden]
      field_simp [ha_pos.ne', hM.ne', p.hb.ne']
      ring
    have hdmin : nullclineGDeriv p (sEMinCrit p) = 0 :=
      hderiv_zero (sEMinCrit p) (by
        have hsub : M - sEMinCrit p = sEMaxCrit p := by linarith
        rw [hsub]
        exact hprod)
    have hdmax : nullclineGDeriv p (sEMaxCrit p) = 0 :=
      hderiv_zero (sEMaxCrit p) (by
        have hsub : M - sEMaxCrit p = sEMinCrit p := by linarith
        rw [hsub, mul_comm]
        exact hprod)
    refine ⟨hmin_pos, hmin_lt_max, hmax_lt_M, hsum, hprod, hdmin, hdmax, ?_⟩
    unfold nullclineG sigmoidInv
    set smax := sEMaxCrit p
    set smin := sEMinCrit p
    have hsub_max : M - smax = smin := by linarith
    have hsub_min : M - smin = smax := by linarith
    have hmax_pos : 0 < smax := lt_trans hmin_pos hmin_lt_max
    have hratio1 : (smax / p.lamE) / (p.fmax - smax / p.lamE) = smax / smin := by
      have : p.fmax - smax / p.lamE = smin / p.lamE := by
        have : p.fmax * p.lamE - smax = smin := hsub_max
        field_simp [p.hlamE.ne']; linarith
      rw [this]
      field_simp [p.hlamE.ne', hmin_pos.ne']
    have hratio2 : (smin / p.lamE) / (p.fmax - smin / p.lamE) = smin / smax := by
      have : p.fmax - smin / p.lamE = smax / p.lamE := by
        have : p.fmax * p.lamE - smin = smax := hsub_min
        field_simp [p.hlamE.ne']; linarith
      rw [this]
      field_simp [p.hlamE.ne', hmax_pos.ne']
    rw [hratio1, hratio2]
    have hlog_inv : Real.log (smin / smax) = -Real.log (smax / smin) := by
      rw [Real.log_div hmin_pos.ne' hmax_pos.ne', Real.log_div hmax_pos.ne' hmin_pos.ne']
      ring
    have hratio_sq : (smax / smin) = p.a * p.γ * (M + D) ^ 2 / (4 * M) := by
      have hsmin_eq : smin = M / (p.a * p.γ * smax) := by
        have hprod' : smin * smax * (p.a * p.γ) = M :=
          (eq_div_iff (mul_pos ha_pos p.hγ).ne').mp hprod
        field_simp [ha_pos.ne', p.hγ.ne', hmax_pos.ne']
        linarith
      have hsmax_def : smax = (M + D) / 2 := hcrit_max
      rw [hsmin_eq, hsmax_def]
      field_simp [ha_pos.ne', p.hγ.ne', hM.ne']
      ring
    have hdiff_s : smax - smin = D := by
      rw [hcrit_max, hcrit_min]
      ring
    rw [hlog_inv, hratio_sq]
    have hlin : (1 / p.b) * (p.a * smax + p.vE - 1 / p.γ * Real.log (p.a * p.γ * (M + D) ^ 2 / (4 * M))) -
        (1 / p.b) * (p.a * smin + p.vE - 1 / p.γ * -Real.log (p.a * p.γ * (M + D) ^ 2 / (4 * M))) =
        (1 / p.b) * (p.a * (smax - smin) - (2 / p.γ) * Real.log (p.a * p.γ * (M + D) ^ 2 / (4 * M))) := by
      ring
    rw [hlin, hdiff_s]
  · intro sE sI hE0 hE1 hI0 hI1
    have hpE : 0 < eqSlopeFactor p.fmax p.γ p.lamE sE := by
      unfold eqSlopeFactor
      have h1 : 0 < sE / p.lamE := div_pos hE0 p.hlamE
      have h2 : 0 < 1 - sE / (p.fmax * p.lamE) := by
        rw [sub_pos, div_lt_one (mul_pos p.hfmax p.hlamE)]; exact hE1
      exact mul_pos (mul_pos p.hγ h1) h2
    have hpI : 0 < eqSlopeFactor p.fmax p.γ p.lamI sI := by
      unfold eqSlopeFactor
      have h1 : 0 < sI / p.lamI := div_pos hI0 p.hlamI
      have h2 : 0 < 1 - sI / (p.fmax * p.lamI) := by
        rw [sub_pos, div_lt_one (mul_pos p.hfmax p.hlamI)]; exact hI1
      exact mul_pos (mul_pos p.hγ h1) h2
    have h12 : jac12 p sE < 0 := by unfold jac12; nlinarith [p.hb]
    have h21 : 0 < jac21 p sI := by unfold jac21; exact mul_pos p.hc hpI
    have h22 : jac22 p sI < 0 := by
      unfold jac22
      have hinv : 0 < 1 / p.lamI := one_div_pos.mpr p.hlamI
      have hd : 0 ≤ p.d * eqSlopeFactor p.fmax p.γ p.lamI sI := mul_nonneg p.hd hpI.le
      linarith
    refine ⟨h12, h21, h22, ?_⟩
    have hsubE : p.fmax * p.lamE - sE ≠ 0 := (sub_pos.mpr hE1).ne'
    have hsubI : p.fmax * p.lamI - sI ≠ 0 := (sub_pos.mpr hI1).ne'
    have hg_id : nullclineGDeriv p sE = jac11 p sE / (-jac12 p sE) := by
      unfold nullclineGDeriv jac11 jac12 eqSlopeFactor
      field_simp [p.hb.ne', p.hγ.ne', p.hfmax.ne', p.hlamE.ne', hE0.ne', hsubE]
      ring
    have hh_id : nullclineHDeriv p sI = (-jac22 p sI) / jac21 p sI := by
      unfold nullclineHDeriv jac21 jac22 eqSlopeFactor
      field_simp [p.hc.ne', p.hγ.ne', p.hfmax.ne', p.hlamI.ne', hI0.ne', hsubI]
      ring
    rw [hg_id, hh_id]
    unfold jacDet
    field_simp [h12.ne, h21.ne', h22.ne]
    ring
  · intro ha_gt
    have hden_pos : 0 < p.a * p.γ * p.fmax * p.lamE - 4 := by
      have h := (div_lt_iff₀ (mul_pos (mul_pos p.hγ p.hfmax) p.hlamE)).mp ha_gt
      linarith
    constructor
    · unfold prop3SlopeRHS
      have hL_pos : 0 < (1 / p.b) * (p.a - 4 / (p.γ * p.fmax * p.lamE)) :=
        mul_pos (one_div_pos.mpr p.hb) (sub_pos.mpr ha_gt)
      have hR_den_pos : 0 < (1 / p.c) * (p.d + 4 / (p.γ * p.fmax * p.lamI)) := by
        have : 0 < 4 / (p.γ * p.fmax * p.lamI) :=
          div_pos (by norm_num) (mul_pos (mul_pos p.hγ p.hfmax) p.hlamI)
        exact mul_pos (one_div_pos.mpr p.hc) (by linarith [p.hd])
      have hrewriteL :
          ((1 / p.b) * (p.a - 4 / (p.γ * p.fmax * p.lamE)))⁻¹ =
            p.b * p.γ * p.fmax * p.lamE / (p.a * p.γ * p.fmax * p.lamE - 4) := by
        field_simp [p.hb.ne', p.hγ.ne', p.hfmax.ne', p.hlamE.ne', hden_pos.ne']
      have hrewriteR :
          (1 / p.c) * (p.d + 4 / (p.γ * p.fmax * p.lamI)) =
            p.d / p.c + 4 / (p.c * p.γ * p.fmax * p.lamI) := by
        field_simp [p.hc.ne', p.hγ.ne', p.hfmax.ne', p.hlamI.ne']
      constructor
      · intro h
        have hinv := (lt_inv_comm₀ hL_pos hR_den_pos).mp h
        rw [hrewriteL, hrewriteR] at hinv
        linarith
      · intro h
        have hinv : (1 / p.c) * (p.d + 4 / (p.γ * p.fmax * p.lamI)) <
            ((1 / p.b) * (p.a - 4 / (p.γ * p.fmax * p.lamE)))⁻¹ := by
          rw [hrewriteL, hrewriteR]; linarith
        exact (lt_inv_comm₀ hL_pos hR_den_pos).mpr hinv
    · intro hf_ne hden_pr_ne heq
      unfold prop3ProofPrintedRHS prop3SlopeRHS at heq
      have hfrac_eq :
          p.b * p.γ * p.fmax * p.lamE / (p.a * p.γ * p.lamE - 4) =
          p.b * p.γ * p.fmax * p.lamE / (p.a * p.γ * p.fmax * p.lamE - 4) := by linarith
      have hnum_ne : p.b * p.γ * p.fmax * p.lamE ≠ 0 :=
        (mul_pos (mul_pos (mul_pos p.hb p.hγ) p.hfmax) p.hlamE).ne'
      have hcross : p.b * p.γ * p.fmax * p.lamE * (p.a * p.γ * p.fmax * p.lamE - 4) =
          p.b * p.γ * p.fmax * p.lamE * (p.a * p.γ * p.lamE - 4) := by
        exact (div_eq_div_iff (sub_ne_zero.mpr hden_pr_ne) hden_pos.ne').mp hfrac_eq
      have hden_eq : p.a * p.γ * p.fmax * p.lamE - 4 = p.a * p.γ * p.lamE - 4 :=
        mul_left_cancel₀ hnum_ne hcross
      have ha_pos : 0 < p.a := lt_trans (div_pos (by norm_num : (0 : ℝ) < 4)
        (mul_pos (mul_pos p.hγ p.hfmax) p.hlamE)) ha_gt
      have hfact : p.a * p.γ * p.lamE * (p.fmax - 1) = 0 := by linarith
      have hprod_ne : p.a * p.γ * p.lamE ≠ 0 :=
        (mul_pos (mul_pos ha_pos p.hγ) p.hlamE).ne'
      have hf1 : p.fmax - 1 = 0 := (mul_eq_zero.mp hfact).resolve_left hprod_ne
      exact hf_ne (sub_eq_zero.mp hf1)

/-! ### Suite 3: Anesthetic `lamI` Monotonicity, Deep Suppression & Hopf Erratum 2 -/

/-- Monotonicity helper for `g(x) - (2/3) x` on `(0, 1)` at `a=10, b=9, lamE=1, fmax=1, gamma=1`. -/
private lemma fig3_nullclineG_slope_le_two_thirds {vE lamI : ℝ} (hlamI : 0 < lamI)
    {x y : ℝ} (hx0 : 0 < x) (hy1 : y < 1) (hxy : x ≤ y) :
    nullclineG (fig3Params vE lamI hlamI) y - (2 / 3 : ℝ) * y ≤
      nullclineG (fig3Params vE lamI hlamI) x - (2 / 3 : ℝ) * x := by
  let p := fig3Params vE lamI hlamI
  let f : ℝ → ℝ := fun s => nullclineG p s - (2 / 3 : ℝ) * s
  have hanti : AntitoneOn f (Set.Ioo 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
    · intro s hs
      have h1 : s < p.fmax * p.lamE := by simpa [p, fig3Params] using hs.2
      exact ((hasDerivAt_nullclineG p hs.1 h1).sub
        ((hasDerivAt_id s).const_mul (2 / 3 : ℝ))).continuousAt.continuousWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo 0 1 := interior_subset hs
      have h1 : s < p.fmax * p.lamE := by simpa [p, fig3Params] using hs'.2
      exact ((hasDerivAt_nullclineG p hs'.1 h1).sub
        ((hasDerivAt_id s).const_mul (2 / 3 : ℝ))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Ioo 0 1 := interior_subset hs
      have h1 : s < p.fmax * p.lamE := by simpa [p, fig3Params] using hs'.2
      have hd : HasDerivAt f (nullclineGDeriv p s - 2 / 3) s :=
        ((hasDerivAt_nullclineG p hs'.1 h1).sub
          ((hasDerivAt_id s).const_mul (2 / 3 : ℝ))).congr_deriv (by ring)
      rw [hd.deriv]
      unfold nullclineGDeriv
      simp only [p, fig3Params, one_mul, mul_one]
      have hprod_pos : 0 < s * (1 - s) := mul_pos hs'.1 (sub_pos.mpr hs'.2)
      have hprod_le : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
      have hinv : (4 : ℝ) ≤ 1 / (s * (1 - s)) := by
        rw [le_div_iff₀ hprod_pos]; linarith
      linarith
  exact hanti ⟨hx0, lt_of_le_of_lt hxy hy1⟩ ⟨lt_of_lt_of_le hx0 hxy, hy1⟩ hxy

/-- Monotonicity helper for `phi(y) = (3/2) y - h(y)` on any interval `[a, b] subset (0, lamI)`
    where `8 * y * (lamI - y) >= lamI` everywhere on `[a, b]`. -/
private lemma fig3_phi_monotoneOn {vE lamI lo hi : ℝ} (hlamI : 0 < lamI)
    (hlo0 : 0 < lo) (hhi1 : hi < lamI)
    (hquad : ∀ y ∈ Set.Icc lo hi, lamI ≤ 8 * y * (lamI - y)) :
    MonotoneOn (fun y => (3 / 2 : ℝ) * y - nullclineH (fig3Params vE lamI hlamI) y)
      (Set.Icc lo hi) := by
  let p := fig3Params vE lamI hlamI
  apply monotoneOn_of_deriv_nonneg (convex_Icc lo hi)
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le hlo0 hy.1
    have hy1 : y < p.fmax * p.lamI := by
      have : y < lamI := lt_of_le_of_lt hy.2 hhi1
      simpa [p, fig3Params] using this
    exact (((hasDerivAt_id y).const_mul (3 / 2 : ℝ)).sub
      (hasDerivAt_nullclineH p hy0 hy1)).continuousAt.continuousWithinAt
  · intro y hy
    have hy' : y ∈ Set.Icc lo hi := interior_subset hy
    have hy0 : 0 < y := lt_of_lt_of_le hlo0 hy'.1
    have hy1 : y < p.fmax * p.lamI := by
      have : y < lamI := lt_of_le_of_lt hy'.2 hhi1
      simpa [p, fig3Params] using this
    exact (((hasDerivAt_id y).const_mul (3 / 2 : ℝ)).sub
      (hasDerivAt_nullclineH p hy0 hy1)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : y ∈ Set.Icc lo hi := interior_subset hy
    have hy0 : 0 < y := lt_of_lt_of_le hlo0 hy'.1
    have hy1 : y < p.fmax * p.lamI := by
      have : y < lamI := lt_of_le_of_lt hy'.2 hhi1
      simpa [p, fig3Params] using this
    have hd : HasDerivAt (fun s => (3 / 2 : ℝ) * s - nullclineH p s)
        (3 / 2 - nullclineHDeriv p y) y :=
      (((hasDerivAt_id y).const_mul (3 / 2 : ℝ)).sub
        (hasDerivAt_nullclineH p hy0 hy1)).congr_deriv (by ring)
    rw [hd.deriv]
    unfold nullclineHDeriv
    simp only [p, fig3Params, one_mul]
    have hden : 0 < y * (lamI - y) := mul_pos hy0 (sub_pos.mpr (lt_of_le_of_lt hy'.2 hhi1))
    have hdiv : lamI / (y * (lamI - y)) ≤ 8 := by
      rw [div_le_iff₀ hden]
      linarith [hquad y hy']
    linarith

/-- Concrete rational `Real.log` estimates used for Erratum 2 (all proved from 5th-order
    Taylor bounds on `exp` without any approximation axioms). -/
private lemma log_73_27_lt_one : Real.log (73 / 27 : ℝ) < 1 := by
  apply log_lt_of_lt_exp (by norm_num)
  have h := taylor5_le_exp (x := 1) (by norm_num)
  linarith

private lemma log_19_6_gt : (114 / 100 : ℝ) < Real.log (19 / 6 : ℝ) := by
  apply lt_log_of_exp_lt (by norm_num)
  have h1 := exp_le_inv_taylor5 (x := 57 / 100) (by norm_num) (by norm_num)
  have h2 : Real.exp (114 / 100 : ℝ) = Real.exp (57 / 100 : ℝ) * Real.exp (57 / 100 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hpos : 0 < Real.exp (57 / 100 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (57 / 100 : ℝ) * Real.exp (57 / 100 : ℝ) ≤
      (1 - (57 / 100 : ℝ) + (57 / 100) ^ 2 / 2 - (57 / 100) ^ 3 / 6 +
        (57 / 100) ^ 4 / 24 - (57 / 100) ^ 5 / 120)⁻¹ *
      (1 - (57 / 100 : ℝ) + (57 / 100) ^ 2 / 2 - (57 / 100) ^ 3 / 6 +
        (57 / 100) ^ 4 / 24 - (57 / 100) ^ 5 / 120)⁻¹ :=
    mul_le_mul h1 h1 hpos.le (by norm_num)
  rw [h2]
  have hnum : (1 - (57 / 100 : ℝ) + (57 / 100) ^ 2 / 2 - (57 / 100) ^ 3 / 6 +
        (57 / 100) ^ 4 / 24 - (57 / 100) ^ 5 / 120)⁻¹ *
      (1 - (57 / 100 : ℝ) + (57 / 100) ^ 2 / 2 - (57 / 100) ^ 3 / 6 +
        (57 / 100) ^ 4 / 24 - (57 / 100) ^ 5 / 120)⁻¹ < 19 / 6 := by norm_num
  linarith

private lemma log_5_lt : Real.log (5 : ℝ) < 163 / 100 := by
  apply log_lt_of_lt_exp (by norm_num)
  have h1 := taylor5_le_exp (x := 163 / 200) (by norm_num)
  have h2 : Real.exp (163 / 100 : ℝ) = Real.exp (163 / 200 : ℝ) * Real.exp (163 / 200 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [h2]
  have hsq : (1 + (163 / 200 : ℝ) + (163 / 200) ^ 2 / 2 + (163 / 200) ^ 3 / 6 +
      (163 / 200) ^ 4 / 24 + (163 / 200) ^ 5 / 120) *
    (1 + (163 / 200 : ℝ) + (163 / 200) ^ 2 / 2 + (163 / 200) ^ 3 / 6 +
      (163 / 200) ^ 4 / 24 + (163 / 200) ^ 5 / 120) ≤
    Real.exp (163 / 200 : ℝ) * Real.exp (163 / 200 : ℝ) :=
    mul_le_mul h1 h1 (by norm_num) (Real.exp_pos _).le
  have hnum : (5 : ℝ) < (1 + (163 / 200 : ℝ) + (163 / 200) ^ 2 / 2 + (163 / 200) ^ 3 / 6 +
      (163 / 200) ^ 4 / 24 + (163 / 200) ^ 5 / 120) *
    (1 + (163 / 200 : ℝ) + (163 / 200) ^ 2 / 2 + (163 / 200) ^ 3 / 6 +
      (163 / 200) ^ 4 / 24 + (163 / 200) ^ 5 / 120) := by norm_num
  linarith

private lemma log_199_31_gt : (183 / 100 : ℝ) < Real.log (199 / 31 : ℝ) := by
  apply lt_log_of_exp_lt (by norm_num)
  have h1 := exp_le_inv_taylor5 (x := 61 / 100) (by norm_num) (by norm_num)
  set U : ℝ := (1 - (61 / 100 : ℝ) + (61 / 100) ^ 2 / 2 - (61 / 100) ^ 3 / 6 +
    (61 / 100) ^ 4 / 24 - (61 / 100) ^ 5 / 120)⁻¹
  have hU_nn : 0 ≤ U := by dsimp [U]; norm_num
  have h2 : Real.exp (183 / 100 : ℝ) = Real.exp (61 / 100 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h2]
  have hcub : Real.exp (61 / 100 : ℝ) ^ 3 ≤ U ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 3
  have hnum : U ^ 3 < 199 / 31 := by dsimp [U]; norm_num
  linarith

private lemma log_33_17_bounds :
    (655 / 1000 : ℝ) < Real.log (33 / 17 : ℝ) ∧ Real.log (33 / 17 : ℝ) < 67 / 100 := by
  constructor
  · apply lt_log_of_exp_lt (by norm_num)
    have h1 := exp_le_inv_taylor5 (x := 655 / 1000) (by norm_num) (by norm_num)
    have hnum : (1 - (655 / 1000 : ℝ) + (655 / 1000) ^ 2 / 2 - (655 / 1000) ^ 3 / 6 +
        (655 / 1000) ^ 4 / 24 - (655 / 1000) ^ 5 / 120)⁻¹ < 33 / 17 := by norm_num
    linarith
  · apply log_lt_of_lt_exp (by norm_num)
    have h1 := taylor5_le_exp (x := 67 / 100) (by norm_num)
    have hnum : (33 / 17 : ℝ) < 1 + (67 / 100 : ℝ) + (67 / 100) ^ 2 / 2 +
        (67 / 100) ^ 3 / 6 + (67 / 100) ^ 4 / 24 + (67 / 100) ^ 5 / 120 := by norm_num
    linarith

private lemma log_12_5_gt : (87 / 100 : ℝ) < Real.log (12 / 5 : ℝ) := by
  apply lt_log_of_exp_lt (by norm_num)
  have h1 := exp_le_inv_taylor5 (x := 87 / 200) (by norm_num) (by norm_num)
  set U : ℝ := (1 - (87 / 200 : ℝ) + (87 / 200) ^ 2 / 2 - (87 / 200) ^ 3 / 6 +
    (87 / 200) ^ 4 / 24 - (87 / 200) ^ 5 / 120)⁻¹
  have h2 : Real.exp (87 / 100 : ℝ) = Real.exp (87 / 200 : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h2]
  have hsq : Real.exp (87 / 200 : ℝ) ^ 2 ≤ U ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h1 2
  have hnum : U ^ 2 < 12 / 5 := by dsimp [U]; norm_num
  linarith

private lemma log_7_3_lt : Real.log (7 / 3 : ℝ) < 86 / 100 := by
  apply log_lt_of_lt_exp (by norm_num)
  have h1 := taylor5_le_exp (x := 86 / 100) (by norm_num)
  have hnum : (7 / 3 : ℝ) < 1 + (86 / 100 : ℝ) + (86 / 100) ^ 2 / 2 +
      (86 / 100) ^ 3 / 6 + (86 / 100) ^ 4 / 24 + (86 / 100) ^ 5 / 120 := by norm_num
  linarith

/-- **Theorem Suite 3 (Figs. 2-10, Comparative Statics, Deep-Anesthesia Suppression &
    Published Erratum 2)**:
    Proves:
    (1) exact Cramer comparative statics at any equilibrium with `det J > 0`: increasing
        anesthetic inhibitory time constant `lamI` strictly lowers excitatory synaptic drive
        (`dS^E_e / dlamI < 0`), increasing sensory excitation `vE` raises both drives, and
        increasing inhibitory threshold `vI` lowers excitatory drive;
    (2) unconditional global deep-anesthesia suppression: for any `M > 0` and any
        `lamI >= M / sigmoid fmax gamma (vI - d * M)`, every equilibrium satisfies `sI >= M`
        and `sE <= lamE * sigmoid fmax gamma (a * fmax * lamE - b * M + vE)`, and hence for
        every `eps > 0` there exists `Lambda > 0` such that all `lamI >= Lambda` force
        `sE < eps`, `tr J < 0`, and `det J > 0` (stabilized deep-anesthesia unconsciousness);
    (3) exact `vE`-involution symmetry `(sE, sI) <-> (1 - sE, 1 - sI)` of the Fig. 3/5
        benchmark around `vE = -1/2`, preserving `tr J` and `det J`;
    (4) **Published Erratum 2 (Figs. 5 & 9 Hopf Threshold Refutations)**: all four claimed
        Hopf bifurcation points (`v_th^E = -1.6`, `v_th^E = +0.6`, `lamI = 0.85`,
        `lamI = 2.3`) are strictly asymptotically stable (`tr J < 0`, not Hopf points!). -/
theorem solution_anesthetic_monotonicity_suppression_and_hopf_erratum2 :
    (∀ (p : MeanFieldParams) (sE sI : ℝ),
      IsMeanFieldEq p sE sI → 0 < jacDet p sE sI →
      let dSE_dlamI := jac12 p sE * (sI / p.lamI ^ 2) / jacDet p sE sI
      let dSI_dlamI := -jac11 p sE * (sI / p.lamI ^ 2) / jacDet p sE sI
      let pE := eqSlopeFactor p.fmax p.γ p.lamE sE
      let pI := eqSlopeFactor p.fmax p.γ p.lamI sI
      let dSE_dvE := -jac22 p sI * pE / jacDet p sE sI
      let dSI_dvE := jac21 p sI * pE / jacDet p sE sI
      let dSE_dvI := jac12 p sE * pI / jacDet p sE sI
      jac11 p sE * dSE_dlamI + jac12 p sE * dSI_dlamI = 0 ∧
      jac21 p sI * dSE_dlamI + jac22 p sI * dSI_dlamI = -(sI / p.lamI ^ 2) ∧
      dSE_dlamI < 0 ∧ 0 < dSE_dvE ∧ 0 < dSI_dvE ∧ dSE_dvI < 0) ∧
    (∀ (p : MeanFieldParams) (M sE sI : ℝ),
      0 < M → M / sigmoid p.fmax p.γ (p.vI - p.d * M) ≤ p.lamI →
      IsMeanFieldEq p sE sI →
      M ≤ sI ∧ sE ≤ p.lamE * sigmoid p.fmax p.γ (p.a * p.fmax * p.lamE - p.b * M + p.vE)) ∧
    (∀ (p0 : MeanFieldParams) (ε : ℝ), 0 < ε →
      ∃ Λ > 0, ∀ (lamI : ℝ) (hlamI : 0 < lamI), Λ ≤ lamI →
        let p : MeanFieldParams := { p0 with lamI := lamI, hlamI := hlamI }
        ∀ sE sI : ℝ, IsMeanFieldEq p sE sI →
          sE < ε ∧ jacTrace p sE sI < 0 ∧ 0 < jacDet p sE sI) ∧
    (∀ (vE sE sI : ℝ),
      (IsMeanFieldEq (fig3Params vE 1 (by norm_num)) sE sI ↔
        IsMeanFieldEq (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI)) ∧
      jacTrace (fig3Params vE 1 (by norm_num)) sE sI =
        jacTrace (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI) ∧
      jacDet (fig3Params vE 1 (by norm_num)) sE sI =
        jacDet (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI)) ∧
    (∀ sE sI : ℝ, IsMeanFieldEq witnessFig5Low sE sI →
      sE < 27 / 100 ∧ jacTrace witnessFig5Low sE sI < -(29 / 1000)) ∧
    (∀ sE sI : ℝ, IsMeanFieldEq witnessFig5High sE sI →
      73 / 100 < sE ∧ jacTrace witnessFig5High sE sI < -(29 / 1000)) ∧
    (∀ sE sI : ℝ, IsMeanFieldEq witnessFig9High sE sI →
      sE < 1 / 6 ∧ jacTrace witnessFig9High sE sI < -(19 / 414)) ∧
    (∀ sE sI : ℝ, IsMeanFieldEq witnessFig9Low sE sI →
      66 / 100 < sE ∧ jacTrace witnessFig9Low sE sI < -(1 / 50)) := by
  have hsymm : ∀ (vE sE sI : ℝ),
      (IsMeanFieldEq (fig3Params vE 1 (by norm_num)) sE sI ↔
        IsMeanFieldEq (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI)) ∧
      jacTrace (fig3Params vE 1 (by norm_num)) sE sI =
        jacTrace (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI) ∧
      jacDet (fig3Params vE 1 (by norm_num)) sE sI =
        jacDet (fig3Params (-1 - vE) 1 (by norm_num)) (1 - sE) (1 - sI) := by
    intro vE sE sI
    have hsig_neg : ∀ x : ℝ, sigmoid 1 1 (-x) = 1 - sigmoid 1 1 x := by
      intro x; unfold sigmoid
      have he : 0 < Real.exp (1 * x) := Real.exp_pos _
      have h1 : 1 + Real.exp (1 * x) ≠ 0 := by linarith
      have hneg : Real.exp (1 * -x) = (Real.exp (1 * x))⁻¹ := by rw [mul_neg, Real.exp_neg]
      rw [hneg]
      have h2 : 1 + (Real.exp (1 * x))⁻¹ ≠ 0 := by positivity
      field_simp [he.ne', h1, h2]; ring
    refine ⟨?_, ?_, ?_⟩
    · unfold IsMeanFieldEq fBar1 fBar2 fig3Params
      have hargE : (10 : ℝ) * (1 - sE) - 9 * (1 - sI) + (-1 - vE) = -(10 * sE - 9 * sI + vE) := by
        ring
      have hargI : (6 : ℝ) * (1 - sE) - 1 * (1 - sI) + -(5 / 2) = -(6 * sE - 1 * sI + -(5 / 2)) := by
        ring
      simp only [div_one]
      rw [hargE, hargI, hsig_neg, hsig_neg]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    · unfold jacTrace jac11 jac22 eqSlopeFactor fig3Params; ring
    · unfold jacDet jac11 jac12 jac21 jac22 eqSlopeFactor fig3Params; ring
  have hfig5_low : ∀ sE sI : ℝ, IsMeanFieldEq witnessFig5Low sE sI →
      sE < 27 / 100 ∧ jacTrace witnessFig5Low sE sI < -(29 / 1000) := by
    intro sE sI heq
    have hnc := (isMeanFieldEq_iff_nullclines witnessFig5Low sE sI).mp heq
    obtain ⟨hE0, hE1, hI0, hI1, hg, hh⟩ := hnc
    have hE1' : sE < 1 := by simpa [witnessFig5Low, fig3Params] using hE1
    have hI1' : sI < 1 := by simpa [witnessFig5Low, fig3Params] using hI1
    have hsE_lt : sE < 27 / 100 := by
      by_contra hge
      push Not at hge
      have hmv : nullclineG witnessFig5Low sE - (2 / 3 : ℝ) * sE ≤
          nullclineG witnessFig5Low (27 / 100) - (2 / 3 : ℝ) * (27 / 100) :=
        fig3_nullclineG_slope_le_two_thirds (vE := -(8 / 5)) (lamI := 1) (by norm_num)
          (x := 27 / 100) (y := sE) (by norm_num) hE1' hge
      have hg27 : nullclineG witnessFig5Low (27 / 100) < 7 / 30 := by
        unfold nullclineG sigmoidInv witnessFig5Low fig3Params
        have hrat : (27 / 100 : ℝ) / 1 / (1 - (27 / 100) / 1) = (73 / 27 : ℝ)⁻¹ := by norm_num
        rw [hrat, Real.log_inv]
        have := log_73_27_lt_one
        linarith
      have hsI_ub : sI < (2 / 3 : ℝ) * sE + 54 / 1000 := by
        linarith
      have hsI_lt_hi : sI ≤ 3 / 4 := by linarith
      have hh24 : nullclineH witnessFig5Low (24 / 100) < 27 / 100 := by
        unfold nullclineH sigmoidInv witnessFig5Low fig3Params
        have hrat : (24 / 100 : ℝ) / 1 / (1 - (24 / 100) / 1) = (19 / 6 : ℝ)⁻¹ := by norm_num
        rw [hrat, Real.log_inv]
        have := log_19_6_gt
        linarith
      have hsI_gt_lo : 24 / 100 ≤ sI := by
        by_contra hlt
        push Not at hlt
        have hmono := strictMonoOn_nullclineH witnessFig5Low ⟨hI0, hI1⟩
          ⟨by norm_num, by unfold witnessFig5Low fig3Params; norm_num⟩ hlt
        rw [← hh] at hmono
        linarith
      have hphi_mono := fig3_phi_monotoneOn (vE := -(8 / 5)) (lamI := 1) (lo := 24 / 100)
        (hi := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy => by nlinarith [hy.1, hy.2])
      have hphi_ge : (3 / 2 : ℝ) * (24 / 100) - nullclineH witnessFig5Low (24 / 100) ≤
          (3 / 2 : ℝ) * sI - nullclineH witnessFig5Low sI :=
        hphi_mono ⟨le_refl _, by norm_num⟩ ⟨hsI_gt_lo, hsI_lt_hi⟩ hsI_gt_lo
      have hphi24 : (81 / 1000 : ℝ) < (3 / 2 : ℝ) * (24 / 100) -
          nullclineH witnessFig5Low (24 / 100) := by linarith
      have hphi_sI : (3 / 2 : ℝ) * sI - sE =
          (3 / 2 : ℝ) * sI - nullclineH witnessFig5Low sI := by rw [← hh]
      linarith
    refine ⟨hsE_lt, ?_⟩
    unfold jacTrace jac11 jac22 eqSlopeFactor witnessFig5Low fig3Params
    simp only [one_mul, div_one]
    have hpI : 0 < sI * (1 - sI) := mul_pos hI0 (sub_pos.mpr hI1')
    have hpE : sE * (1 - sE) < (27 / 100) * (73 / 100) := by
      have : (27 / 100 : ℝ) * (73 / 100) - sE * (1 - sE) =
          (27 / 100 - sE) * (73 / 100 - sE) := by ring
      have h1 : 0 < 27 / 100 - sE := by linarith
      have h2 : 0 < 73 / 100 - sE := by linarith
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, hsymm, hfig5_low, ?_, ?_, ?_⟩
  · intro p sE sI heq hdet
    obtain ⟨hE0, hE1, hI0, hI1, _, _⟩ := (isMeanFieldEq_iff_nullclines p sE sI).mp heq
    have hpE : 0 < eqSlopeFactor p.fmax p.γ p.lamE sE := by
      unfold eqSlopeFactor
      exact mul_pos (mul_pos p.hγ (div_pos hE0 p.hlamE))
        (sub_pos.mpr ((div_lt_one (mul_pos p.hfmax p.hlamE)).mpr hE1))
    have hpI : 0 < eqSlopeFactor p.fmax p.γ p.lamI sI := by
      unfold eqSlopeFactor
      exact mul_pos (mul_pos p.hγ (div_pos hI0 p.hlamI))
        (sub_pos.mpr ((div_lt_one (mul_pos p.hfmax p.hlamI)).mpr hI1))
    have h12 : jac12 p sE < 0 := by unfold jac12; nlinarith [p.hb]
    have h21 : 0 < jac21 p sI := by unfold jac21; exact mul_pos p.hc hpI
    have h22 : jac22 p sI < 0 := by
      unfold jac22
      have := one_div_pos.mpr p.hlamI
      have := mul_nonneg p.hd hpI.le
      linarith
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ring
    · have hdet_ne : jacDet p sE sI ≠ 0 := hdet.ne'
      calc jac21 p sI * (jac12 p sE * (sI / p.lamI ^ 2) / jacDet p sE sI) +
            jac22 p sI * (-jac11 p sE * (sI / p.lamI ^ 2) / jacDet p sE sI)
          = -(jac11 p sE * jac22 p sI - jac12 p sE * jac21 p sI) / jacDet p sE sI *
            (sI / p.lamI ^ 2) := by ring
        _ = -(jacDet p sE sI / jacDet p sE sI) * (sI / p.lamI ^ 2) := by unfold jacDet; ring
        _ = -(sI / p.lamI ^ 2) := by rw [div_self hdet_ne]; ring
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h12 (div_pos hI0 (sq_pos_of_pos p.hlamI))) hdet
    · exact div_pos (mul_pos (neg_pos.mpr h22) hpE) hdet
    · exact div_pos (mul_pos h21 hpE) hdet
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h12 hpI) hdet
  · intro p M sE sI hM hlamI heq
    obtain ⟨hE0, hE1, _, _, _, _⟩ := (isMeanFieldEq_iff_nullclines p sE sI).mp heq
    obtain ⟨hf1, hf2⟩ := heq
    unfold fBar1 at hf1; unfold fBar2 at hf2
    have hI_eq : sI = p.lamI * sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI) := by
      field_simp [p.hlamI.ne'] at hf2 ⊢; linarith
    have hE_eq : sE = p.lamE * sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE) := by
      field_simp [p.hlamE.ne'] at hf1 ⊢; linarith
    have hsI_ge : M ≤ sI := by
      by_contra hlt
      push Not at hlt
      have harg : p.vI - p.d * M ≤ p.c * sE - p.d * sI + p.vI := by
        have hcE : 0 ≤ p.c * sE := mul_nonneg p.hc.le hE0.le
        have hdI : p.d * sI ≤ p.d * M := mul_le_mul_of_nonneg_left hlt.le p.hd
        linarith
      have hsig_le := (strictMono_sigmoid p.hfmax p.hγ).monotone harg
      have hsig_pos : 0 < sigmoid p.fmax p.γ (p.vI - p.d * M) :=
        (sigmoid_bounds p.hfmax _).1
      have hmul : M ≤ p.lamI * sigmoid p.fmax p.γ (p.vI - p.d * M) := by
        have := (div_le_iff₀ hsig_pos).mp hlamI
        linarith
      have hstep : p.lamI * sigmoid p.fmax p.γ (p.vI - p.d * M) ≤ sI := by
        rw [hI_eq]
        exact mul_le_mul_of_nonneg_left hsig_le p.hlamI.le
      linarith
    refine ⟨hsI_ge, ?_⟩
    rw [hE_eq]
    have hargE : p.a * sE - p.b * sI + p.vE ≤ p.a * p.fmax * p.lamE - p.b * M + p.vE := by
      have haE : p.a * sE ≤ p.a * (p.fmax * p.lamE) := mul_le_mul_of_nonneg_left hE1.le p.ha
      have hbI : p.b * M ≤ p.b * sI := mul_le_mul_of_nonneg_left hsI_ge p.hb.le
      linarith
    exact mul_le_mul_of_nonneg_left
      ((strictMono_sigmoid p.hfmax p.hγ).monotone hargE) p.hlamE.le
  · intro p0 ε hε
    set δ : ℝ := min ε (1 / ((p0.a + 1) * p0.γ))
    have hδ : 0 < δ := lt_min hε (one_div_pos.mpr (mul_pos (by linarith [p0.ha]) p0.hγ))
    have hδ_le_ε : δ ≤ ε := min_le_left _ _
    have hδ_lt_a : p0.a * p0.γ * δ < 1 := by
      have h1 : δ ≤ 1 / ((p0.a + 1) * p0.γ) := min_le_right _ _
      have hden : 0 < (p0.a + 1) * p0.γ := mul_pos (by linarith [p0.ha]) p0.hγ
      have h2 : (p0.a + 1) * p0.γ * δ ≤ 1 := by
        have := (le_div_iff₀ hden).mp h1
        linarith
      have h3 : 0 < p0.γ * δ := mul_pos p0.hγ hδ
      linarith
    set K : ℝ := Real.log (p0.lamE * p0.fmax / δ + 1)
    set M : ℝ := max 1 ((p0.a * p0.fmax * p0.lamE + p0.vE + K / p0.γ) / p0.b + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    set Λ : ℝ := M / sigmoid p0.fmax p0.γ (p0.vI - p0.d * M)
    have hsig_pos : 0 < sigmoid p0.fmax p0.γ (p0.vI - p0.d * M) := (sigmoid_bounds p0.hfmax _).1
    refine ⟨Λ, div_pos hM_pos hsig_pos, ?_⟩
    intro lamI hlamI hge
    dsimp only
    set p : MeanFieldParams := { p0 with lamI := lamI, hlamI := hlamI }
    intro sE sI heq
    obtain ⟨hE0, hE1, hI0, hI1, _, _⟩ := (isMeanFieldEq_iff_nullclines p sE sI).mp heq
    have hsupp : M ≤ sI ∧
        sE ≤ p.lamE * sigmoid p.fmax p.γ (p.a * p.fmax * p.lamE - p.b * M + p.vE) := by
      obtain ⟨hf1, hf2⟩ := heq
      unfold fBar1 at hf1; unfold fBar2 at hf2
      have hI_eq : sI = p.lamI * sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI) := by
        field_simp [p.hlamI.ne'] at hf2 ⊢; linarith
      have hE_eq : sE = p.lamE * sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE) := by
        field_simp [p.hlamE.ne'] at hf1 ⊢; linarith
      have hsI_ge : M ≤ sI := by
        by_contra hlt
        push Not at hlt
        have harg : p.vI - p.d * M ≤ p.c * sE - p.d * sI + p.vI := by
          have hcE : 0 ≤ p.c * sE := mul_nonneg p.hc.le hE0.le
          have hdI : p.d * sI ≤ p.d * M := mul_le_mul_of_nonneg_left hlt.le p.hd
          linarith
        have hsig_le := (strictMono_sigmoid p.hfmax p.hγ).monotone harg
        have hmul : M ≤ p.lamI * sigmoid p.fmax p.γ (p.vI - p.d * M) := by
          have : Λ ≤ p.lamI := hge
          have h := (div_le_iff₀ hsig_pos).mp this
          simpa [p] using h
        have hstep : p.lamI * sigmoid p.fmax p.γ (p.vI - p.d * M) ≤ sI := by
          rw [hI_eq]
          exact mul_le_mul_of_nonneg_left hsig_le p.hlamI.le
        linarith
      refine ⟨hsI_ge, ?_⟩
      rw [hE_eq]
      have hargE : p.a * sE - p.b * sI + p.vE ≤ p.a * p.fmax * p.lamE - p.b * M + p.vE := by
        have haE : p.a * sE ≤ p.a * (p.fmax * p.lamE) := mul_le_mul_of_nonneg_left hE1.le p.ha
        have hbI : p.b * M ≤ p.b * sI := mul_le_mul_of_nonneg_left hsI_ge p.hb.le
        linarith
      exact mul_le_mul_of_nonneg_left
        ((strictMono_sigmoid p.hfmax p.hγ).monotone hargE) p.hlamE.le
    have hM_ge : (p0.a * p0.fmax * p0.lamE + p0.vE + K / p0.γ) / p0.b + 1 ≤ M :=
      le_max_right _ _
    have harg_lt : p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE) < -K := by
      have h1 : p0.a * p0.fmax * p0.lamE + p0.vE + K / p0.γ + p0.b ≤ p0.b * M := by
        have := mul_le_mul_of_nonneg_left hM_ge p0.hb.le
        have hrew : p0.b * ((p0.a * p0.fmax * p0.lamE + p0.vE + K / p0.γ) / p0.b + 1) =
            p0.a * p0.fmax * p0.lamE + p0.vE + K / p0.γ + p0.b := by
          field_simp [p0.hb.ne']
        linarith
      have h2 : p0.a * p0.fmax * p0.lamE - p0.b * M + p0.vE < -(K / p0.γ) := by
        linarith [p0.hb]
      have h3 := mul_lt_mul_of_pos_left h2 p0.hγ
      have h4 : p0.γ * -(K / p0.γ) = -K := by field_simp [p0.hγ.ne']
      rw [h4] at h3
      exact h3
    have hsE_lt_δ : sE < δ := by
      have hsig_le : sigmoid p.fmax p.γ (p.a * p.fmax * p.lamE - p.b * M + p.vE) ≤
          p.fmax * Real.exp (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE)) := by
        unfold sigmoid
        have hden : 1 ≤ 1 + Real.exp (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE)) := by
          linarith [Real.exp_pos (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE))]
        exact div_le_self (mul_nonneg p.hfmax.le (Real.exp_pos _).le) hden
      have hexp_lt : Real.exp (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE)) <
          Real.exp (-K) := Real.exp_lt_exp.mpr harg_lt
      have hdenK_pos : 0 < p0.lamE * p0.fmax / δ + 1 :=
        add_pos (div_pos (mul_pos p0.hlamE p0.hfmax) hδ) zero_lt_one
      have hexpK : Real.exp (-K) = (p0.lamE * p0.fmax / δ + 1)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log hdenK_pos]
      have hbound : p.lamE * (p.fmax * Real.exp (-K)) < δ := by
        rw [hexpK]
        change p0.lamE * (p0.fmax * (p0.lamE * p0.fmax / δ + 1)⁻¹) < δ
        rw [← mul_assoc, mul_inv_lt_iff₀ hdenK_pos]
        field_simp [hδ.ne']
        linarith
      have hstep1 : sE ≤ p.lamE * (p.fmax * Real.exp (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE))) :=
        le_trans hsupp.2 (mul_le_mul_of_nonneg_left hsig_le p.hlamE.le)
      have hstep2 : p.lamE * (p.fmax * Real.exp (p.γ * (p.a * p.fmax * p.lamE - p.b * M + p.vE))) <
          p.lamE * (p.fmax * Real.exp (-K)) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_lt p.hfmax) p.hlamE
      linarith
    have hj11 : jac11 p sE < 0 := by
      unfold jac11 eqSlopeFactor
      have h1 : 1 - sE / (p.fmax * p.lamE) ≤ 1 := by
        have : 0 ≤ sE / (p.fmax * p.lamE) := div_nonneg hE0.le (mul_pos p.hfmax p.hlamE).le
        linarith
      have h2 : p.γ * (sE / p.lamE) * (1 - sE / (p.fmax * p.lamE)) ≤ p.γ * (sE / p.lamE) :=
        mul_le_of_le_one_right (mul_nonneg p.hγ.le (div_nonneg hE0.le p.hlamE.le)) h1
      have h3 : p.a * (p.γ * (sE / p.lamE) * (1 - sE / (p.fmax * p.lamE))) ≤
          (p.a * p.γ * sE) / p.lamE := by
        have := mul_le_mul_of_nonneg_left h2 p.ha
        have hrew : p.a * (p.γ * (sE / p.lamE)) = p.a * p.γ * sE / p.lamE := by ring
        linarith
      have h4 : p.a * p.γ * sE < 1 := by
        have : p.a * p.γ * sE ≤ p.a * p.γ * δ :=
          mul_le_mul_of_nonneg_left hsE_lt_δ.le (mul_nonneg p.ha p.hγ.le)
        exact lt_of_le_of_lt this hδ_lt_a
      have h5 : p.a * p.γ * sE / p.lamE < 1 / p.lamE :=
        div_lt_div_of_pos_right h4 p.hlamE
      linarith
    have hpE : 0 < eqSlopeFactor p.fmax p.γ p.lamE sE := by
      unfold eqSlopeFactor
      exact mul_pos (mul_pos p.hγ (div_pos hE0 p.hlamE))
        (sub_pos.mpr ((div_lt_one (mul_pos p.hfmax p.hlamE)).mpr hE1))
    have hpI : 0 < eqSlopeFactor p.fmax p.γ p.lamI sI := by
      unfold eqSlopeFactor
      exact mul_pos (mul_pos p.hγ (div_pos hI0 p.hlamI))
        (sub_pos.mpr ((div_lt_one (mul_pos p.hfmax p.hlamI)).mpr hI1))
    have hj12 : jac12 p sE < 0 := by unfold jac12; nlinarith [p.hb]
    have hj21 : 0 < jac21 p sI := by unfold jac21; exact mul_pos p.hc hpI
    have hj22 : jac22 p sI < 0 := by
      unfold jac22
      have := one_div_pos.mpr p.hlamI
      have := mul_nonneg p.hd hpI.le
      linarith
    refine ⟨lt_of_lt_of_le hsE_lt_δ hδ_le_ε, ?_, ?_⟩
    · unfold jacTrace; linarith
    · unfold jacDet
      have hprod1 : 0 < jac11 p sE * jac22 p sI := mul_pos_of_neg_of_neg hj11 hj22
      have hprod2 : jac12 p sE * jac21 p sI < 0 := mul_neg_of_neg_of_pos hj12 hj21
      linarith
  · intro sE sI heq
    have hs := hsymm (3 / 5) sE sI
    have hlow_eq : IsMeanFieldEq witnessFig5Low (1 - sE) (1 - sI) := by
      have hparam : fig3Params (-1 - (3 / 5 : ℝ)) 1 (by norm_num) = witnessFig5Low := by
        unfold witnessFig5Low fig3Params; congr 1; norm_num
      rw [← hparam]
      exact hs.1.mp heq
    obtain ⟨hlt, htr⟩ := hfig5_low (1 - sE) (1 - sI) hlow_eq
    have hparam_tr : jacTrace witnessFig5High sE sI = jacTrace witnessFig5Low (1 - sE) (1 - sI) := by
      have h1 := hs.2.1
      have hparam : fig3Params (-1 - (3 / 5 : ℝ)) 1 (by norm_num) = witnessFig5Low := by
        unfold witnessFig5Low fig3Params; congr 1; norm_num
      rw [hparam] at h1
      exact h1
    exact ⟨by linarith, by linarith⟩
  · intro sE sI heq
    have hnc := (isMeanFieldEq_iff_nullclines witnessFig9High sE sI).mp heq
    obtain ⟨hE0, hE1, hI0, hI1, hg, hh⟩ := hnc
    have hE1' : sE < 1 := by simpa [witnessFig9High, fig3Params] using hE1
    have hI1' : sI < 23 / 10 := by simpa [witnessFig9High, fig3Params] using hI1
    have hsE_lt : sE < 1 / 6 := by
      by_contra hge
      push Not at hge
      have hmv : nullclineG witnessFig9High sE - (2 / 3 : ℝ) * sE ≤
          nullclineG witnessFig9High (1 / 6) - (2 / 3 : ℝ) * (1 / 6) :=
        fig3_nullclineG_slope_le_two_thirds (vE := -(1 / 2)) (lamI := 23 / 10)
          (by norm_num) (x := 1 / 6) (y := sE) (by norm_num) hE1' hge
      have hg16 : nullclineG witnessFig9High (1 / 6) < 28 / 90 := by
        unfold nullclineG sigmoidInv witnessFig9High fig3Params
        have hrat : (1 / 6 : ℝ) / 1 / (1 - (1 / 6) / 1) = (5 : ℝ)⁻¹ := by norm_num
        rw [hrat, Real.log_inv]
        have := log_5_lt
        linarith
      have hsI_ub : sI < (2 / 3 : ℝ) * sE + 1 / 5 := by
        linarith
      have hsI_lt_hi : sI ≤ 1 := by linarith
      have hh31 : nullclineH witnessFig9High (31 / 100) < 49 / 300 := by
        unfold nullclineH sigmoidInv witnessFig9High fig3Params
        have hrat : (31 / 100 : ℝ) / (23 / 10) / (1 - (31 / 100) / (23 / 10)) =
            (199 / 31 : ℝ)⁻¹ := by norm_num
        rw [hrat, Real.log_inv]
        have := log_199_31_gt
        linarith
      have hsI_gt_lo : 31 / 100 ≤ sI := by
        by_contra hlt
        push Not at hlt
        have hmono := strictMonoOn_nullclineH witnessFig9High ⟨hI0, hI1⟩
          ⟨by norm_num, by unfold witnessFig9High fig3Params; norm_num⟩ hlt
        rw [← hh] at hmono
        linarith
      have hphi_mono := fig3_phi_monotoneOn (vE := -(1 / 2)) (lamI := 23 / 10) (lo := 31 / 100)
        (hi := 1) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy => by nlinarith [hy.1, hy.2])
      have hphi_ge : (3 / 2 : ℝ) * (31 / 100) - nullclineH witnessFig9High (31 / 100) ≤
          (3 / 2 : ℝ) * sI - nullclineH witnessFig9High sI :=
        hphi_mono ⟨le_refl _, by norm_num⟩ ⟨hsI_gt_lo, hsI_lt_hi⟩ hsI_gt_lo
      have hphi31 : (3 / 10 : ℝ) < (3 / 2 : ℝ) * (31 / 100) -
          nullclineH witnessFig9High (31 / 100) := by linarith
      have hphi_sI : (3 / 2 : ℝ) * sI - sE =
          (3 / 2 : ℝ) * sI - nullclineH witnessFig9High sI := by rw [← hh]
      linarith
    refine ⟨hsE_lt, ?_⟩
    unfold jacTrace jac11 jac22 eqSlopeFactor witnessFig9High fig3Params
    simp only [one_mul, div_one, one_div]
    have hpI : 0 < (sI * (23 / 10 : ℝ)⁻¹) * (1 - sI * (23 / 10 : ℝ)⁻¹) := by
      have h1 : 0 < sI * (23 / 10 : ℝ)⁻¹ := by positivity
      have h2 : 0 < 1 - sI * (23 / 10 : ℝ)⁻¹ := by linarith
      exact mul_pos h1 h2
    have hpE : sE * (1 - sE) < (1 / 6) * (5 / 6) := by
      have : (1 / 6 : ℝ) * (5 / 6) - sE * (1 - sE) = (1 / 6 - sE) * (5 / 6 - sE) := by ring
      have h1 : 0 < 1 / 6 - sE := by linarith
      have h2 : 0 < 5 / 6 - sE := by linarith
      nlinarith
    have hrewI : (sI / (23 / 10 : ℝ)) * (1 - sI / (23 / 10 : ℝ)) =
        (sI * (23 / 10 : ℝ)⁻¹) * (1 - sI * (23 / 10 : ℝ)⁻¹) := by ring
    norm_num at hpI ⊢
    linarith
  · intro sE sI heq
    have hnc := (isMeanFieldEq_iff_nullclines witnessFig9Low sE sI).mp heq
    obtain ⟨hE0, hE1, hI0, hI1, hg, hh⟩ := hnc
    have hE1' : sE < 1 := by simpa [witnessFig9Low, fig3Params] using hE1
    have hI1' : sI < 17 / 20 := by simpa [witnessFig9Low, fig3Params] using hI1
    have hg66_bounds : 603 / 1000 < nullclineG witnessFig9Low (66 / 100) ∧
        nullclineG witnessFig9Low (66 / 100) < 605 / 1000 := by
      unfold nullclineG sigmoidInv witnessFig9Low fig3Params
      have hrat : (66 / 100 : ℝ) / 1 / (1 - (66 / 100) / 1) = 33 / 17 := by norm_num
      rw [hrat]
      obtain ⟨hl, hu⟩ := log_33_17_bounds
      constructor <;> linarith
    have hsE_gt : 66 / 100 < sE := by
      by_contra hle
      push Not at hle
      have hmv : nullclineG witnessFig9Low (66 / 100) - (2 / 3 : ℝ) * (66 / 100) ≤
          nullclineG witnessFig9Low sE - (2 / 3 : ℝ) * sE :=
        fig3_nullclineG_slope_le_two_thirds (vE := -(1 / 2)) (lamI := 17 / 20)
          (by norm_num) (x := sE) (y := 66 / 100) hE0 (by norm_num) hle
      have hsI_lb : (2 / 3 : ℝ) * sE + 163 / 1000 < sI := by
        linarith [hg66_bounds.1]
      have hsI_gt_lo : 163 / 1000 ≤ sI := by linarith
      have hh60 : 661 / 1000 < nullclineH witnessFig9Low (60 / 100) := by
        unfold nullclineH sigmoidInv witnessFig9Low fig3Params
        have hrat : (60 / 100 : ℝ) / (17 / 20) / (1 - (60 / 100) / (17 / 20)) = 12 / 5 := by
          norm_num
        rw [hrat]
        have := log_12_5_gt
        linarith
      have hsI_lt_hi : sI ≤ 60 / 100 := by
        by_contra hgt
        push Not at hgt
        have hmono := strictMonoOn_nullclineH witnessFig9Low
          ⟨by norm_num, by unfold witnessFig9Low fig3Params; norm_num⟩ ⟨hI0, hI1⟩ hgt
        rw [← hh] at hmono
        linarith
      have hphi_mono := fig3_phi_monotoneOn (vE := -(1 / 2)) (lamI := 17 / 20) (lo := 163 / 1000)
        (hi := 60 / 100) (by norm_num) (by norm_num) (by norm_num)
        (fun y hy => by nlinarith [hy.1, hy.2])
      have hphi_le : (3 / 2 : ℝ) * sI - nullclineH witnessFig9Low sI ≤
          (3 / 2 : ℝ) * (60 / 100) - nullclineH witnessFig9Low (60 / 100) :=
        hphi_mono ⟨hsI_gt_lo, hsI_lt_hi⟩ ⟨by norm_num, le_refl _⟩ hsI_lt_hi
      have hphi60 : (3 / 2 : ℝ) * (60 / 100) - nullclineH witnessFig9Low (60 / 100) <
          (3 / 2 : ℝ) * (163 / 1000) := by linarith
      have hphi_sI : (3 / 2 : ℝ) * sI - sE =
          (3 / 2 : ℝ) * sI - nullclineH witnessFig9Low sI := by rw [← hh]
      linarith
    have hsI_gt_595 : 595 / 1000 < sI := by
      have hh595 : nullclineH witnessFig9Low (595 / 1000) < 66 / 100 := by
        unfold nullclineH sigmoidInv witnessFig9Low fig3Params
        have hrat : (595 / 1000 : ℝ) / (17 / 20) / (1 - (595 / 1000) / (17 / 20)) = 7 / 3 := by
          norm_num
        rw [hrat]
        have := log_7_3_lt
        linarith
      by_contra hle
      push Not at hle
      have hmono := (strictMonoOn_nullclineH witnessFig9Low).monotoneOn ⟨hI0, hI1⟩
        ⟨by norm_num, by unfold witnessFig9Low fig3Params; norm_num⟩ hle
      rw [← hh] at hmono
      linarith
    have hsI_lt_76 : sI < 76 / 100 := by
      have hg89_lt : nullclineG witnessFig9Low (89 / 100) < 76 / 100 := by
        have hmv : nullclineG witnessFig9Low (89 / 100) - (2 / 3 : ℝ) * (89 / 100) ≤
            nullclineG witnessFig9Low (66 / 100) - (2 / 3 : ℝ) * (66 / 100) :=
          fig3_nullclineG_slope_le_two_thirds (vE := -(1 / 2)) (lamI := 17 / 20)
            (by norm_num) (x := 66 / 100) (y := 89 / 100) (by norm_num) (by norm_num) (by norm_num)
        linarith [hg66_bounds.2]
      by_cases hle89 : sE ≤ 89 / 100
      · have hmv : nullclineG witnessFig9Low sE - (2 / 3 : ℝ) * sE ≤
            nullclineG witnessFig9Low (66 / 100) - (2 / 3 : ℝ) * (66 / 100) :=
          fig3_nullclineG_slope_le_two_thirds (vE := -(1 / 2)) (lamI := 17 / 20)
            (by norm_num) (x := 66 / 100) (y := sE) (by norm_num) hE1' hsE_gt.le
        rw [← hg] at hmv
        linarith [hg66_bounds.2]
      · push Not at hle89
        have hanti89 : AntitoneOn (nullclineG witnessFig9Low) (Set.Ico (89 / 100) 1) := by
          apply antitoneOn_of_deriv_nonpos (convex_Ico (89 / 100) 1)
          · intro s hs
            have h0 : 0 < s := by linarith [hs.1]
            have h1 : s < witnessFig9Low.fmax * witnessFig9Low.lamE := by
              simpa [witnessFig9Low, fig3Params] using hs.2
            exact (hasDerivAt_nullclineG witnessFig9Low h0 h1).continuousAt.continuousWithinAt
          · intro s hs
            have hs' : s ∈ Set.Ico (89 / 100) 1 := interior_subset hs
            have h0 : 0 < s := by linarith [hs'.1]
            have h1 : s < witnessFig9Low.fmax * witnessFig9Low.lamE := by
              simpa [witnessFig9Low, fig3Params] using hs'.2
            exact (hasDerivAt_nullclineG witnessFig9Low h0 h1).differentiableAt.differentiableWithinAt
          · intro s hs
            have hs' : s ∈ Set.Ico (89 / 100) 1 := interior_subset hs
            have h0 : 0 < s := by linarith [hs'.1]
            have h1 : s < witnessFig9Low.fmax * witnessFig9Low.lamE := by
              simpa [witnessFig9Low, fig3Params] using hs'.2
            rw [(hasDerivAt_nullclineG witnessFig9Low h0 h1).deriv]
            unfold nullclineGDeriv witnessFig9Low fig3Params
            simp only [one_mul, mul_one]
            have hprod_pos : 0 < s * (1 - s) := mul_pos h0 (sub_pos.mpr hs'.2)
            have hprod_le : s * (1 - s) ≤ (89 / 100 : ℝ) * (11 / 100) := by
              nlinarith [hs'.1, hs'.2]
            have hinv : (10 : ℝ) ≤ 1 / (s * (1 - s)) := by
              rw [le_div_iff₀ hprod_pos]; linarith
            linarith
        have hge := hanti89 ⟨le_refl _, by norm_num⟩ ⟨hle89.le, hE1'⟩ hle89.le
        rw [← hg] at hge
        linarith
    refine ⟨hsE_gt, ?_⟩
    unfold jacTrace jac11 jac22 eqSlopeFactor witnessFig9Low fig3Params
    simp only [one_mul, div_one, one_div]
    have hpE : sE * (1 - sE) < (66 / 100) * (34 / 100) := by
      have : (66 / 100 : ℝ) * (34 / 100) - sE * (1 - sE) = (sE - 66 / 100) * (sE - 34 / 100) := by
        ring
      have h1 : 0 < sE - 66 / 100 := by linarith
      have h2 : 0 < sE - 34 / 100 := by linarith
      nlinarith
    set q : ℝ := sI / (17 / 20 : ℝ)
    have hq_lo : 7 / 10 < q := by dsimp [q]; linarith
    have hq_hi : q < 76 / 85 := by dsimp [q]; linarith
    have hpI : (76 / 85 : ℝ) * (9 / 85) < q * (1 - q) := by
      have : q * (1 - q) - (76 / 85 : ℝ) * (9 / 85) = (76 / 85 - q) * (q - 9 / 85) := by ring
      have h1 : 0 < 76 / 85 - q := by linarith
      have h2 : 0 < q - 9 / 85 := by linarith
      nlinarith
    have hrew : sI * (17 / 20 : ℝ)⁻¹ * (1 - sI * (17 / 20 : ℝ)⁻¹) = q * (1 - q) := by
      dsimp [q]; ring
    norm_num at hrew ⊢
    linarith

/-! ### Suite 4: First-Order Network Lyapunov Theorem (Thm. 2), Prop. 4 & Remark 1 Erratum 3 -/

/-- Exact derivative of a symmetric quadratic form `S(t)^T P S(t)` along `HasDerivAt S dS t`. -/
private lemma hasDerivAt_quadForm {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ)
    (hPsymm : P.transpose = P) {S dS : ℝ → Fin m → ℝ} {t : ℝ}
    (hderiv : ∀ i : Fin m, HasDerivAt (fun u => S u i) (dS t i) t) :
    HasDerivAt (fun u => quadForm P (S u))
      (2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i) t := by
  have hterm : ∀ i : Fin m,
      HasDerivAt (fun u => S u i * Matrix.mulVec P (S u) i)
        (dS t i * Matrix.mulVec P (S t) i + S t i * Matrix.mulVec P (dS t) i) t := by
    intro i
    have hmv : HasDerivAt (fun u => Matrix.mulVec P (S u) i) (Matrix.mulVec P (dS t) i) t := by
      unfold Matrix.mulVec dotProduct
      simpa using HasDerivAt.fun_sum (u := Finset.univ)
        (fun j _ => (hderiv j).const_mul (P i j))
    exact (hderiv i).mul hmv
  have hsum : HasDerivAt (fun u => ∑ i : Fin m, S u i * Matrix.mulVec P (S u) i)
      (∑ i : Fin m, (dS t i * Matrix.mulVec P (S t) i + S t i * Matrix.mulVec P (dS t) i)) t :=
    HasDerivAt.fun_sum (fun i _ => hterm i)
  have hsym : ∑ i : Fin m, dS t i * Matrix.mulVec P (S t) i =
      ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : P j i = P i j := by
      have := congrFun (congrFun hPsymm i) j
      simpa [Matrix.transpose_apply] using this
    rw [hij]
    ring
  exact hsum.congr_deriv (by rw [Finset.sum_add_distrib, hsym]; ring)

/-- **Theorem Suite 4 (Eqs. 25-49, Proposition 4, Definitions 1-3, Remark 1, Theorem 2 &
    Published Erratum 3)**:
    Proves:
    (1) elementary ReLU inequalities (`0 <= [x]_+`, `x <= [x]_+`, monotonicity,
        `[x]_+^2 <= x^2`, `[x + y]_+ <= [x]_+` for `y <= 0`);
    (2) **Proposition 4** (trajectory-level nonnegativity of Eqs. 25-26);
    (3) **Comparison lower bound** on uninhibited inhibitory neurons `S^I_2` (Eqs. 42-46):
        `S^I_2i(t) >= min(S^I_2i(0), tau_i * eta_i) = w_i` for all `t >= 0`;
    (4) **Theorem 2** partial quadratic Lyapunov dissipation
        `d/dt (S^T P S) <= -S^T Omega S <= -mu ||S||_2^2` and global exponential decay
        `||S(t)||_2^2 <= (c2 / c1) ||S(0)||_2^2 exp(-(mu / c2) t)` plus the corrected
        pairwise synchronization bound `|S_i(t) - S_j(t)|^2 <= (2 c2 / c1) ||S(0)||_2^2 exp(-(mu / c2) t)`;
    (5) **Published Erratum 3 (Refutation of Remark 1 & Definition 3)**: concrete 2-neuron
        decoupled network `dS_1/dt = -S_1, dS_2/dt = -2 S_2` satisfying all Theorem 2 LMIs
        (`P = Q = R = I_2, Omega = diag(1, 3) > 0`) and Definition 1 global exponential
        stability (`||S(t)||_2^2 <= ||S(0)||_2^2 e^{-2t}`), yet refuting Definition 3 at
        `S_0 = (1, 1)` where `|S_1(0) - S_2(0)| = 0` while `|S_1(t) - S_2(t)| = e^{-t} - e^{-2t} > 0`. -/
theorem solution_first_order_network_lyapunov_and_remark1_erratum3 :
    (∀ x y : ℝ,
      0 ≤ reluAct x ∧ x ≤ reluAct x ∧ (x ≤ y → reluAct x ≤ reluAct y) ∧
      (reluAct x) ^ 2 ≤ x ^ 2 ∧ (y ≤ 0 → reluAct (x + y) ≤ reluAct x)) ∧
    (∀ {n : ℕ} (τ : Fin n → ℝ) (S dS inp : ℝ → Fin n → ℝ),
      (∀ i, 0 < τ i) →
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun u => S u i) (dS t i) t) →
      (∀ t ≥ 0, ∀ i, dS t i = -(1 / τ i) * S t i + reluAct (inp t i)) →
      (∀ i, 0 ≤ S 0 i) →
      ∀ t ≥ 0, ∀ i, 0 ≤ S t i) ∧
    (∀ {nE n2 : ℕ} (τ2 η : Fin n2 → ℝ) (A2IE : Matrix (Fin n2) (Fin nE) ℝ)
      (SE : ℝ → Fin nE → ℝ) (SI2 dSI2 vI2 : ℝ → Fin n2 → ℝ),
      (∀ i, 0 < τ2 i) → (∀ i j, 0 ≤ A2IE i j) →
      (∀ t ≥ 0, ∀ j, 0 ≤ SE t j) → (∀ t ≥ 0, ∀ i, η i ≤ vI2 t i) →
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun u => SI2 u i) (dSI2 t i) t) →
      (∀ t ≥ 0, ∀ i, dSI2 t i = -(1 / τ2 i) * SI2 t i +
        reluAct (Matrix.mulVec A2IE (SE t) i + vI2 t i)) →
      ∀ t ≥ 0, ∀ i,
        (SI2 0 i - τ2 i * η i) * Real.exp (-(t / τ2 i)) + τ2 i * η i ≤ SI2 t i ∧
        min (SI2 0 i) (τ2 i * η i) ≤ SI2 t i) ∧
    (∀ {m n2 : ℕ} (τ : Fin m → ℝ)
      (P Q : Matrix (Fin m) (Fin m) ℝ) (r : Fin m → ℝ)
      (Atilde : Matrix (Fin m) (Fin m) ℝ) (Btilde : Matrix (Fin m) (Fin n2) ℝ)
      (c1 c2 μ : ℝ) (w : Fin n2 → ℝ)
      (S dS vth : ℝ → Fin m → ℝ) (SI2 : ℝ → Fin n2 → ℝ),
      (∀ i, 0 < τ i) → (∀ i, 0 < r i) →
      P.transpose = P → (∀ i j, Btilde i j ≤ 0) →
      BlockLMIHolds P Q (Matrix.diagonal r) →
      0 < c1 → 0 < c2 → 0 < μ →
      (∀ x : Fin m → ℝ, c1 * normSq x ≤ quadForm P x ∧ quadForm P x ≤ c2 * normSq x) →
      (∀ x : Fin m → ℝ, μ * normSq x ≤
        quadForm (thm2Omega P Q (Matrix.diagonal r) (Matrix.diagonal (fun i => 1 / τ i)) Atilde) x) →
      (∀ t ≥ 0, ∀ j, w j ≤ SI2 t j) →
      (∀ t ≥ 0, ∀ i, vth t i + Matrix.mulVec Btilde w i ≤ 0) →
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun u => S u i) (dS t i) t) →
      (∀ t ≥ 0, ∀ i, dS t i = -(1 / τ i) * S t i +
        reluAct (Matrix.mulVec Atilde (S t) i + Matrix.mulVec Btilde (SI2 t) i + vth t i)) →
      (∀ t ≥ 0,
        HasDerivAt (fun u => quadForm P (S u))
          (2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i) t ∧
        2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i ≤ -(μ * normSq (S t))) ∧
      (∀ t ≥ 0,
        normSq (S t) ≤ (c2 / c1) * normSq (S 0) * Real.exp (-(μ / c2 * t)) ∧
        ∀ i j : Fin m, (S t i - S t j) ^ 2 ≤
          (2 * c2 / c1) * normSq (S 0) * Real.exp (-(μ / c2 * t)))) ∧
    (let L2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
     let I2 : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let sol : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ) :=
       fun s0 t => ![s0 0 * Real.exp (-t), s0 1 * Real.exp (-(2 * t))]
     BlockLMIHolds I2 I2 I2 ∧
     (∀ x : Fin 2 → ℝ, normSq x ≤ quadForm (thm2Omega I2 I2 I2 L2 0) x) ∧
     (∀ (s0 : Fin 2 → ℝ) (t : ℝ), 0 ≤ t →
       normSq (sol s0 t) ≤ normSq s0 * Real.exp (-(2 * t))) ∧
     (∀ (ρ p : ℝ), 0 < ρ → 0 < p →
       ∃ (s0 : Fin 2 → ℝ) (t : ℝ), (∀ i, 0 ≤ s0 i) ∧ 0 < t ∧
         ρ * Real.exp (-(p * t)) * |s0 0 - s0 1| < |sol s0 t 0 - sol s0 t 1|)) := by
  have hrelu : ∀ x y : ℝ,
      0 ≤ reluAct x ∧ x ≤ reluAct x ∧ (x ≤ y → reluAct x ≤ reluAct y) ∧
      (reluAct x) ^ 2 ≤ x ^ 2 ∧ (y ≤ 0 → reluAct (x + y) ≤ reluAct x) := by
    intro x y
    unfold reluAct
    refine ⟨le_max_right _ _, le_max_left _ _, fun h => max_le_max h (le_refl _), ?_,
      fun hy => max_le_max (by linarith) (le_refl _)⟩
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx]; nlinarith
    · rw [max_eq_left hx]
  refine ⟨hrelu, ?_, ?_, ?_, ?_⟩
  · intro n τ S dS inp hτ hd hode hS0 t ht i
    have hlo := firstOrder_lower_envelope (y := fun u => S u i) (y' := fun u => dS u i)
      (a := 1 / τ i) (c := 0) (t0 := 0) (one_div_pos.mpr (hτ i))
      (fun u hu => hd u hu i)
      (fun u hu => by
        rw [hode u hu i]
        have hnn := (hrelu (inp u i) 0).1
        linarith)
      t ht
    rw [zero_div, sub_zero, add_zero] at hlo
    exact le_trans (mul_nonneg (hS0 i) (Real.exp_pos _).le) hlo
  · intro nE n2 τ2 η A2IE SE SI2 dSI2 vI2 hτ2 hA2 hSE_nn hvI2 hd hode t ht i
    have hlo := firstOrder_lower_envelope (y := fun u => SI2 u i) (y' := fun u => dSI2 u i)
      (a := 1 / τ2 i) (c := η i) (t0 := 0) (one_div_pos.mpr (hτ2 i))
      (fun u hu => hd u hu i)
      (fun u hu => by
        rw [hode u hu i]
        have hmv_nn : 0 ≤ Matrix.mulVec A2IE (SE u) i := by
          unfold Matrix.mulVec dotProduct
          exact Finset.sum_nonneg fun j _ => mul_nonneg (hA2 i j) (hSE_nn u hu j)
        have h1 : η i ≤ Matrix.mulVec A2IE (SE u) i + vI2 u i := by
          linarith [hvI2 u hu i]
        have h2 : Matrix.mulVec A2IE (SE u) i + vI2 u i ≤
            reluAct (Matrix.mulVec A2IE (SE u) i + vI2 u i) := (hrelu _ 0).2.1
        linarith)
      t ht
    have hdiv : η i / (1 / τ2 i) = τ2 i * η i := by field_simp [(hτ2 i).ne']
    have harg : -(1 / τ2 i * (t - 0)) = -(t / τ2 i) := by ring
    rw [hdiv, harg] at hlo
    refine ⟨hlo, le_trans ?_ hlo⟩
    have hw0 : 0 ≤ Real.exp (-(t / τ2 i)) := (Real.exp_pos _).le
    have hw1 : Real.exp (-(t / τ2 i)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (hτ2 i).le))
    exact min_le_convex_comb hw0 hw1
  · intro m n2 τ P Q r Atilde Btilde c1 c2 μ w S dS vth SI2
      hτ hr hPsymm hB hLMI hc1 hc2 hμ hP_bnd hOm hSI2_ge hvth_le hd hode
    set L : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => 1 / τ i)
    set R : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal r
    have hstep : ∀ t ≥ 0,
        HasDerivAt (fun u => quadForm P (S u))
          (2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i) t ∧
        2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i ≤ -(μ * normSq (S t)) := by
      intro t ht
      refine ⟨hasDerivAt_quadForm P hPsymm (fun i => hd t ht i), ?_⟩
      set fvec : Fin m → ℝ := fun i =>
        reluAct (Matrix.mulVec Atilde (S t) i + Matrix.mulVec Btilde (SI2 t) i + vth t i)
      have hdS_eq : dS t = fun i => -(Matrix.mulVec L (S t) i) + fvec i := by
        ext i
        rw [hode t ht i]
        simp only [L, Matrix.mulVec_diagonal, fvec]
        ring
      have hVdot : 2 * ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i =
          -quadForm (P * L + L * P) (S t) + 2 * ∑ i : Fin m, S t i * Matrix.mulVec P fvec i := by
        have hlin : ∀ i, Matrix.mulVec P (dS t) i =
            -Matrix.mulVec P (Matrix.mulVec L (S t)) i + Matrix.mulVec P fvec i := by
          intro i
          rw [hdS_eq]
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        have hsum_split : ∑ i : Fin m, S t i * Matrix.mulVec P (dS t) i =
            -(∑ i : Fin m, S t i * Matrix.mulVec (P * L) (S t) i) +
            ∑ i : Fin m, S t i * Matrix.mulVec P fvec i := by
          simp_rw [hlin, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            Matrix.mulVec_mulVec]
        have hPL_eq : quadForm (P * L + L * P) (S t) =
            2 * ∑ i : Fin m, S t i * Matrix.mulVec (P * L) (S t) i := by
          unfold quadForm
          have hadd : ∀ i, Matrix.mulVec (P * L + L * P) (S t) i =
              Matrix.mulVec (P * L) (S t) i + Matrix.mulVec (L * P) (S t) i := by
            intro i; simp [Matrix.add_mulVec]
          simp_rw [hadd, mul_add, Finset.sum_add_distrib]
          have hsym_LP : ∑ i : Fin m, S t i * Matrix.mulVec (L * P) (S t) i =
              ∑ i : Fin m, S t i * Matrix.mulVec (P * L) (S t) i := by
            have htr : L * P = (P * L).transpose := by
              rw [Matrix.transpose_mul, hPsymm]
              simp only [L, Matrix.diagonal_transpose]
            rw [htr]
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          linarith
        linarith
      have hlmi_t : 2 * ∑ i : Fin m, S t i * Matrix.mulVec P fvec i ≤
          quadForm Q (S t) + quadForm R fvec := by
        linarith [hLMI (S t) fvec]
      have hf_quad : quadForm R fvec ≤ quadForm (Atilde.transpose * R * Atilde) (S t) := by
        have hdiag_f : quadForm R fvec = ∑ i : Fin m, r i * (fvec i) ^ 2 := by
          unfold quadForm
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [R, Matrix.mulVec_diagonal]
          ring
        have hdiag_A : quadForm (Atilde.transpose * R * Atilde) (S t) =
            ∑ i : Fin m, r i * (Matrix.mulVec Atilde (S t) i) ^ 2 := by
          unfold quadForm
          have hstep_mv : ∀ i : Fin m,
              Matrix.mulVec (Atilde.transpose * R * Atilde) (S t) i =
                Matrix.mulVec Atilde.transpose
                  (fun k => r k * Matrix.mulVec Atilde (S t) k) i := by
            intro i
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            dsimp only [R]
            congr 1
            funext k
            exact Matrix.mulVec_diagonal r (Atilde.mulVec (S t)) k
          simp_rw [hstep_mv]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hdiag_f, hdiag_A]
        refine Finset.sum_le_sum fun i _ => ?_
        have hB_le : Matrix.mulVec Btilde (SI2 t) i ≤ Matrix.mulVec Btilde w i := by
          unfold Matrix.mulVec dotProduct
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonpos_left (hSI2_ge t ht j) (hB i j)
        have hy_le : Matrix.mulVec Btilde (SI2 t) i + vth t i ≤ 0 := by
          linarith [hvth_le t ht i]
        have hf_le : fvec i ≤ reluAct (Matrix.mulVec Atilde (S t) i) := by
          dsimp [fvec]
          have hrew : Matrix.mulVec Atilde (S t) i + Matrix.mulVec Btilde (SI2 t) i + vth t i =
              Matrix.mulVec Atilde (S t) i + (Matrix.mulVec Btilde (SI2 t) i + vth t i) := by ring
          rw [hrew]
          exact (hrelu _ _).2.2.2.2 hy_le
        have hf_nn : 0 ≤ fvec i := (hrelu _ 0).1
        have hsq1 : (fvec i) ^ 2 ≤ (reluAct (Matrix.mulVec Atilde (S t) i)) ^ 2 :=
          pow_le_pow_left₀ hf_nn hf_le 2
        have hsq2 : (reluAct (Matrix.mulVec Atilde (S t) i)) ^ 2 ≤
            (Matrix.mulVec Atilde (S t) i) ^ 2 := (hrelu _ 0).2.2.2.1
        exact mul_le_mul_of_nonneg_left (le_trans hsq1 hsq2) (hr i).le
      have hOm_expand : quadForm (thm2Omega P Q R L Atilde) (S t) =
          quadForm (P * L + L * P) (S t) - quadForm Q (S t) -
          quadForm (Atilde.transpose * R * Atilde) (S t) := by
        unfold thm2Omega quadForm
        simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have hOm_ge := hOm (S t)
      linarith
    refine ⟨hstep, ?_⟩
    have hV_upper := firstOrder_upper_envelope
      (y := fun u => quadForm P (S u))
      (y' := fun u => 2 * ∑ i : Fin m, S u i * Matrix.mulVec P (dS u) i)
      (a := μ / c2) (c := 0) (t0 := 0) (div_pos hμ hc2)
      (fun u hu => (hstep u hu).1)
      (fun u hu => by
        have h1 := (hstep u hu).2
        have h2 := (hP_bnd (S u)).2
        have h3 : μ / c2 * quadForm P (S u) ≤ μ * normSq (S u) := by
          have := mul_le_mul_of_nonneg_left h2 (div_pos hμ hc2).le
          have hrew : μ / c2 * (c2 * normSq (S u)) = μ * normSq (S u) := by
            field_simp [hc2.ne']
          linarith
        linarith)
    intro t ht
    have hVt := hV_upper t ht
    rw [zero_div, sub_zero, add_zero, sub_zero] at hVt
    have h1 := (hP_bnd (S t)).1
    have h2 := (hP_bnd (S 0)).2
    have hnorm : normSq (S t) ≤ (c2 / c1) * normSq (S 0) * Real.exp (-(μ / c2 * t)) := by
      have hle : c1 * normSq (S t) ≤ c2 * normSq (S 0) * Real.exp (-(μ / c2 * t)) := by
        calc c1 * normSq (S t) ≤ quadForm P (S t) := h1
          _ ≤ quadForm P (S 0) * Real.exp (-(μ / c2 * t)) := hVt
          _ ≤ c2 * normSq (S 0) * Real.exp (-(μ / c2 * t)) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      have hdiv := (le_div_iff₀' hc1).mpr hle
      have hrew : c2 * normSq (S 0) * Real.exp (-(μ / c2 * t)) / c1 =
          c2 / c1 * normSq (S 0) * Real.exp (-(μ / c2 * t)) := by ring
      linarith
    refine ⟨hnorm, ?_⟩
    intro i j
    have hdiff : (S t i - S t j) ^ 2 ≤ 2 * normSq (S t) := by
      have hsq : (S t i - S t j) ^ 2 ≤ 2 * ((S t i) ^ 2 + (S t j) ^ 2) := by
        nlinarith [sq_nonneg (S t i + S t j)]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, sq, mul_zero]
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => sq_nonneg _)
      · have hpair : (S t i) ^ 2 + (S t j) ^ 2 ≤ normSq (S t) := by
          unfold normSq
          have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => sq_nonneg (S t k))
          rw [Finset.sum_pair hij] at hle
          exact hle
        linarith
    have h2 := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 2)
    have h2' : 2 * (c2 / c1 * normSq (S 0) * Real.exp (-(μ / c2 * t))) =
        2 * c2 / c1 * normSq (S 0) * Real.exp (-(μ / c2 * t)) := by ring
    linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y
      unfold quadForm
      simp only [Matrix.one_mulVec, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    · intro x
      unfold normSq quadForm thm2Omega
      simp only [Matrix.mul_zero, sub_zero, Matrix.one_mul, Matrix.mul_one,
        Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_diagonal, Matrix.one_mulVec,
        Pi.sub_apply, Pi.add_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue]
      nlinarith [sq_nonneg (x 1)]
    · intro s0 t ht
      unfold normSq
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      have h1 : (s0 0 * Real.exp (-t)) ^ 2 = (s0 0) ^ 2 * Real.exp (-(2 * t)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have h2 : (s0 1 * Real.exp (-(2 * t))) ^ 2 = (s0 1) ^ 2 * Real.exp (-(4 * t)) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      have hexp : Real.exp (-(4 * t)) ≤ Real.exp (-(2 * t)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [h1, h2]
      nlinarith [sq_nonneg (s0 1)]
    · intro ρ p _ _
      refine ⟨![1, 1], 1, ?_, by norm_num, ?_⟩
      · intro i; fin_cases i <;> norm_num
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          sub_self, abs_zero, mul_zero, one_mul, mul_one]
        have hlt : Real.exp (-2 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_lt_exp.mpr (by norm_num)
        rw [abs_of_pos (sub_pos.mpr hlt)]
        exact sub_pos.mpr hlt

/-! ### Suite 5: Saturated Firing-Rate Network & Theorem 3 Anesthetic Extinction -/

/-- **Theorem Suite 5 (Eqs. 52-62, Theorem 3)**:
    Proves:
    (1) elementary bounds on the saturated firing-rate function `satAct fmax` (Eq. 52);
    (2) upper envelope `S^E_i(t) <= max(S^E_i(0), tau^E_i * f_max)` (Eqs. 54-56);
    (3) refined asymptotic lower envelope on `S^I_2` (Eqs. 57-59): for EVERY `eps > 0`
        (without needing the paper's restrictive initial-condition sign hypothesis), there
        exists `t1 >= 0` such that `S^I_2i(t) >= tau^I_2i * min(f_max, eta_i) - eps` for all
        `t >= t1`;
    (4) **Theorem 3** finite-time cutoff and exponential extinction
        `0 <= S^E_i(t) <= S^E_i(t1) * exp(-(t - t1) / tau^E_i)` under Eq. (53);
    (5) counterexample proving `S^E(t) -> 0` alone does not imply Definition 2 across all
        `n_E + q` states `(S^E, S^I_1)` when an inhibitory neuron in `S^I_1` receives no input
        from `S^I_2` (`A^II_2 = 0`) and has positive threshold `v_th1^I > 0`. -/
theorem solution_first_order_anesthetic_suppression_thm3 :
    (∀ fmax x y : ℝ, 0 < fmax →
      0 ≤ satAct fmax x ∧ satAct fmax x ≤ fmax ∧
      (x ≤ y → satAct fmax x ≤ satAct fmax y) ∧
      (x ≤ 0 → satAct fmax x = 0) ∧
      (0 ≤ x → satAct fmax x = min fmax x)) ∧
    (∀ {nE n1 n2 : ℕ} {fmax ε : ℝ} (τE : Fin nE → ℝ) (τ2 : Fin n2 → ℝ)
      (AEE : Matrix (Fin nE) (Fin nE) ℝ) (AEI1 : Matrix (Fin nE) (Fin n1) ℝ)
      (AEI2 : Matrix (Fin nE) (Fin n2) ℝ) (A2IE : Matrix (Fin n2) (Fin nE) ℝ)
      (η : Fin n2 → ℝ) (β : Fin nE → ℝ)
      (SE dSE vE : ℝ → Fin nE → ℝ) (SI1 : ℝ → Fin n1 → ℝ) (SI2 dSI2 vI2 : ℝ → Fin n2 → ℝ),
      0 < fmax → 0 < ε →
      (∀ i, 0 < τE i) → (∀ i, 0 < τ2 i) →
      (∀ i j, 0 ≤ AEE i j) → (∀ i j, AEI1 i j ≤ 0) →
      (∀ i j, AEI2 i j ≤ 0) → (∀ i j, 0 ≤ A2IE i j) →
      (∀ j, 0 < η j) → (∀ t ≥ 0, ∀ j, 0 ≤ SI1 t j) →
      (∀ i, 0 ≤ SE 0 i) → (∀ t ≥ 0, ∀ i, vE t i ≤ β i) →
      (∀ t ≥ 0, ∀ j, η j ≤ vI2 t j) →
      (∀ t ≥ 0, ∀ i, HasDerivAt (fun u => SE u i) (dSE t i) t) →
      (∀ t ≥ 0, ∀ j, HasDerivAt (fun u => SI2 u j) (dSI2 t j) t) →
      (∀ t ≥ 0, ∀ i, dSE t i = -(1 / τE i) * SE t i +
        satAct fmax (Matrix.mulVec AEE (SE t) i + Matrix.mulVec AEI1 (SI1 t) i +
          Matrix.mulVec AEI2 (SI2 t) i + vE t i)) →
      (∀ t ≥ 0, ∀ j, dSI2 t j = -(1 / τ2 j) * SI2 t j +
        satAct fmax (Matrix.mulVec A2IE (SE t) j + vI2 t j)) →
      (∀ i,
        Matrix.mulVec AEE (fun k => max (SE 0 k) (τE k * fmax)) i +
        Matrix.mulVec AEI2 (fun j => τ2 j * min fmax (η j) - ε) i + β i ≤ 0) →
      (∀ t ≥ 0, ∀ i, 0 ≤ SE t i ∧ SE t i ≤ max (SE 0 i) (τE i * fmax)) ∧
      ∃ t1 ≥ 0,
        (∀ t ≥ t1, ∀ j, τ2 j * min fmax (η j) - ε ≤ SI2 t j) ∧
        (∀ t ≥ t1, ∀ i, 0 ≤ SE t i ∧ SE t i ≤ SE t1 i * Real.exp (-((t - t1) / τE i)))) ∧
    (∀ (fmax τ1 v1 : ℝ), 0 < fmax → 0 < τ1 → 0 < v1 →
      let sI1star := τ1 * min fmax v1;
      -(1 / τ1) * sI1star + satAct fmax v1 = 0 ∧ 0 < sI1star ∧ |0 - sI1star| = sI1star) := by
  have hsat : ∀ fmax x y : ℝ, 0 < fmax →
      0 ≤ satAct fmax x ∧ satAct fmax x ≤ fmax ∧
      (x ≤ y → satAct fmax x ≤ satAct fmax y) ∧
      (x ≤ 0 → satAct fmax x = 0) ∧
      (0 ≤ x → satAct fmax x = min fmax x) := by
    intro fmax x y hf
    unfold satAct
    refine ⟨le_min hf.le (le_max_right _ _), min_le_left _ _,
      fun h => min_le_min (le_refl _) (max_le_max h (le_refl _)),
      fun hx => by rw [max_eq_right hx, min_eq_right hf.le],
      fun hx => by rw [max_eq_left hx]⟩
  refine ⟨hsat, ?_, ?_⟩
  · intro nE n1 n2 fmax ε τE τ2 AEE AEI1 AEI2 A2IE η β SE dSE vE SI1 SI2 dSI2 vI2
      hfmax hε hτE hτ2 hAEE hAEI1 hAEI2 hA2IE hη hSI1_nn hSE0 hvE hvI2 hdE hdI2
      hodeE hodeI2 hEq53
    have hSE_box : ∀ t ≥ 0, ∀ i, 0 ≤ SE t i ∧ SE t i ≤ max (SE 0 i) (τE i * fmax) := by
      intro t ht i
      have hlo := firstOrder_lower_envelope (y := fun u => SE u i) (y' := fun u => dSE u i)
        (a := 1 / τE i) (c := 0) (t0 := 0) (one_div_pos.mpr (hτE i))
        (fun u hu => hdE u hu i)
        (fun u hu => by
          rw [hodeE u hu i]
          have hnn := (hsat fmax (Matrix.mulVec AEE (SE u) i + Matrix.mulVec AEI1 (SI1 u) i +
            Matrix.mulVec AEI2 (SI2 u) i + vE u i) 0 hfmax).1
          linarith)
        t ht
      rw [zero_div, sub_zero, add_zero] at hlo
      have hhi := firstOrder_upper_envelope (y := fun u => SE u i) (y' := fun u => dSE u i)
        (a := 1 / τE i) (c := fmax) (t0 := 0) (one_div_pos.mpr (hτE i))
        (fun u hu => hdE u hu i)
        (fun u hu => by
          rw [hodeE u hu i]
          have hle := (hsat fmax (Matrix.mulVec AEE (SE u) i + Matrix.mulVec AEI1 (SI1 u) i +
            Matrix.mulVec AEI2 (SI2 u) i + vE u i) 0 hfmax).2.1
          linarith)
        t ht
      have hdiv : fmax / (1 / τE i) = τE i * fmax := by field_simp [(hτE i).ne']
      have harg : -(1 / τE i * (t - 0)) = -(t / τE i) := by ring
      rw [hdiv, harg] at hhi
      have hw0 : 0 ≤ Real.exp (-(t / τE i)) := (Real.exp_pos _).le
      have hw1 : Real.exp (-(t / τE i)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht (hτE i).le))
      exact ⟨le_trans (mul_nonneg (hSE0 i) (Real.exp_pos _).le) hlo,
        le_trans hhi (convex_comb_le_max hw0 hw1)⟩
    have hSI2_env : ∀ t ≥ 0, ∀ j,
        (SI2 0 j - τ2 j * min fmax (η j)) * Real.exp (-(t / τ2 j)) +
          τ2 j * min fmax (η j) ≤ SI2 t j := by
      intro t ht j
      have hlo := firstOrder_lower_envelope (y := fun u => SI2 u j) (y' := fun u => dSI2 u j)
        (a := 1 / τ2 j) (c := min fmax (η j)) (t0 := 0) (one_div_pos.mpr (hτ2 j))
        (fun u hu => hdI2 u hu j)
        (fun u hu => by
          rw [hodeI2 u hu j]
          have hmv_nn : 0 ≤ Matrix.mulVec A2IE (SE u) j := by
            unfold Matrix.mulVec dotProduct
            exact Finset.sum_nonneg fun k _ => mul_nonneg (hA2IE j k) (hSE_box u hu k).1
          have harg : η j ≤ Matrix.mulVec A2IE (SE u) j + vI2 u j := by
            linarith [hvI2 u hu j]
          have hmon := (hsat fmax (η j) (Matrix.mulVec A2IE (SE u) j + vI2 u j) hfmax).2.2.1 harg
          have hval := (hsat fmax (η j) 0 hfmax).2.2.2.2 (hη j).le
          linarith)
        t ht
      have hdiv : min fmax (η j) / (1 / τ2 j) = τ2 j * min fmax (η j) := by
        field_simp [(hτ2 j).ne']
      have harg : -(1 / τ2 j * (t - 0)) = -(t / τ2 j) := by ring
      rwa [hdiv, harg] at hlo
    have hex_t1 : ∃ t1 ≥ 0, ∀ t ≥ t1, ∀ j : Fin n2,
        τ2 j * min fmax (η j) - ε ≤ SI2 t j := by
      let T : Fin n2 → ℝ := fun j =>
        max 0 (τ2 j * Real.log ((|SI2 0 j - τ2 j * min fmax (η j)| + 1) / ε))
      -- Uniform finite upper bound valid even when `n2 = 0`:
      refine ⟨∑ j : Fin n2, T j, Finset.sum_nonneg (fun j _ => le_max_left _ _), ?_⟩
      intro t ht j
      have hT_le : T j ≤ t := le_trans
        (Finset.single_le_sum (f := T) (fun k _ => le_max_left 0 _) (Finset.mem_univ j)) ht
      have ht0 : 0 ≤ t := le_trans (le_max_left 0 _) hT_le
      have h1 := hSI2_env t ht0 j
      set gap := SI2 0 j - τ2 j * min fmax (η j)
      have hlog_le : τ2 j * Real.log ((|gap| + 1) / ε) ≤ t :=
        le_trans (le_max_right 0 _) hT_le
      have hdiv_le : Real.log ((|gap| + 1) / ε) ≤ t / τ2 j :=
        (le_div_iff₀ (hτ2 j)).mpr (by linarith)
      have hexp_le : Real.exp (-(t / τ2 j)) ≤ ε / (|gap| + 1) := by
        have hpos : 0 < (|gap| + 1) / ε := div_pos (by positivity) hε
        have h2 : (|gap| + 1) / ε ≤ Real.exp (t / τ2 j) := by
          rw [← Real.exp_log hpos]
          exact Real.exp_le_exp.mpr hdiv_le
        rw [Real.exp_neg]
        have h3 : (Real.exp (t / τ2 j))⁻¹ ≤ ((|gap| + 1) / ε)⁻¹ :=
          inv_anti₀ hpos h2
        rwa [inv_div] at h3
      have hprod_le : |gap| * Real.exp (-(t / τ2 j)) ≤ ε := by
        calc |gap| * Real.exp (-(t / τ2 j))
            ≤ |gap| * (ε / (|gap| + 1)) := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
          _ ≤ (|gap| + 1) * (ε / (|gap| + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by positivity)).le
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hneg_ge : -ε ≤ gap * Real.exp (-(t / τ2 j)) := by
        have h4 : -(|gap| * Real.exp (-(t / τ2 j))) ≤ gap * Real.exp (-(t / τ2 j)) := by
          have := neg_abs_le gap
          nlinarith [Real.exp_pos (-(t / τ2 j))]
        linarith
      linarith
    obtain ⟨t1, ht1_nn, hSI2_cut⟩ := hex_t1
    refine ⟨hSE_box, t1, ht1_nn, hSI2_cut, ?_⟩
    intro t ht i
    have ht0 : 0 ≤ t := le_trans ht1_nn ht
    have hhi := firstOrder_upper_envelope (y := fun u => SE u i) (y' := fun u => dSE u i)
      (a := 1 / τE i) (c := 0) (t0 := t1) (one_div_pos.mpr (hτE i))
      (fun u hu => hdE u (le_trans ht1_nn hu) i)
      (fun u hu => by
        have hu0 : 0 ≤ u := le_trans ht1_nn hu
        rw [hodeE u hu0 i]
        have hEE : Matrix.mulVec AEE (SE u) i ≤
            Matrix.mulVec AEE (fun k => max (SE 0 k) (τE k * fmax)) i := by
          unfold Matrix.mulVec dotProduct
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hSE_box u hu0 k).2 (hAEE i k)
        have hEI1 : Matrix.mulVec AEI1 (SI1 u) i ≤ 0 := by
          unfold Matrix.mulVec dotProduct
          exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (hAEI1 i j) (hSI1_nn u hu0 j)
        have hEI2 : Matrix.mulVec AEI2 (SI2 u) i ≤
            Matrix.mulVec AEI2 (fun j => τ2 j * min fmax (η j) - ε) i := by
          unfold Matrix.mulVec dotProduct
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonpos_left (hSI2_cut u hu j) (hAEI2 i j)
        have harg_le : Matrix.mulVec AEE (SE u) i + Matrix.mulVec AEI1 (SI1 u) i +
            Matrix.mulVec AEI2 (SI2 u) i + vE u i ≤ 0 := by
          linarith [hvE u hu0 i, hEq53 i]
        rw [(hsat fmax _ 0 hfmax).2.2.2.1 harg_le]
        ring_nf; exact le_refl _)
      t ht
    rw [zero_div, sub_zero, add_zero] at hhi
    have harg : -(1 / τE i * (t - t1)) = -((t - t1) / τE i) := by ring
    rw [harg] at hhi
    exact ⟨(hSE_box t ht0 i).1, hhi⟩
  · intro fmax τ1 v1 hfmax hτ1 hv1
    dsimp only
    have hpos : 0 < τ1 * min fmax v1 := mul_pos hτ1 (lt_min hfmax hv1)
    refine ⟨?_, hpos, ?_⟩
    · rw [(hsat fmax v1 0 hfmax).2.2.2.2 hv1.le]
      field_simp [hτ1.ne']
      ring
    · rw [zero_sub, abs_neg, abs_of_pos hpos]

/-! ### Suite 6: Second-Order Erlang Model (Biphasic Response), Prop. 5, Thms. 4-5 & Erratum 4 -/

/-- Exact auxiliary-factor identity: if `u(t) = S'(t) + (1/tau) S(t)`, then
    `u'(t) + (1/tau) u(t) = S''(t) + (2/tau) S'(t) + (1/tau^2) S(t)`. -/
private lemma hasDerivAt_secondOrder_aux {S dS ddS : ℝ → ℝ} {τ t : ℝ}
    (hd1 : HasDerivAt S (dS t) t) (hd2 : HasDerivAt dS (ddS t) t) :
    HasDerivAt (fun u => dS u + (1 / τ) * S u) (ddS t + (1 / τ) * dS t) t ∧
    (ddS t + (1 / τ) * dS t) + (1 / τ) * (dS t + (1 / τ) * S t) =
      ddS t + (2 / τ) * dS t + (1 / τ ^ 2) * S t := by
  refine ⟨hd2.add (hd1.const_mul (1 / τ)), by ring⟩

/-- **Theorem Suite 6 (Eqs. 63-125, Proposition 5, Theorems 4-5 & Published Erratum 4)**:
    Proves:
    (1) **Erlang postsynaptic potential kernel** `alpha(t) = B * t * exp(-t / lam)` (Eq. 63):
        exact derivative `B * (1 - t / lam) * exp(-t / lam)`, unique global peak at delayed
        time `t_peak = lam` with peak amplitude `B * lam * exp(-1)` (driving the biphasic
        excitation overshoot before hypnotic suppression);
    (2) **Proposition 5** (nonnegativity of second-order synaptic drives via `u = S' + S/lam`,
        Eqs. 84-87): `u(t) >= u(0) exp(-t/lam) >= 0` and `S(t) >= S(0) exp(-t/lam) >= 0`;
    (3) **Two-stage comparison envelopes** (Eqs. 91-97 & 99-101) AND **repaired Theorem 5
        post-cutoff second-order decay** `S(t) <= (S(t3) + u(t3) (t - t3)) exp(-(t - t3)/tau)`
        together with **Published Erratum 4 (Part C)**: concrete scalar witness showing Eq. (108)'s
        integration from `t_2 > 0` using `S(0)` and `exp(-t/tau)` instead of `S(t_2)` and
        `exp(-(t - t_2)/tau)` fails even at `t = t_2` when `S(t_2) < S(0)`;
    (4) **Second-order mean-field deviation cancellation** (Eqs. 115, 122-125) and exact
        rescaled equilibrium equivalence between Eqs. (124)-(125) and first-order Eqs. (15)-(16)
        with effective time constants `(lamE^2, lamI^2)`;
    (5) **Repaired Theorem 4 symmetrized Lyapunov dissipation** with `Gamma_corr` and
        `P_hat * Gamma_corr + Gamma_corr^T * P_hat`, plus **Published Erratum 4 (Parts A & B)**:
        block-dimension mismatch `nE != nE + q` for `q > 0` in Eq. (79)'s `Gamma`, and
        non-symmetry `(I * Gamma + Gamma * I)_{0,1} = -2 != 2 ell^2 = (I * Gamma + Gamma * I)_{1,0}`
        of Eq. (89)'s untransposed Lyapunov operator! -/
theorem solution_second_order_erlang_and_erratum4 :
    (∀ B lam : ℝ, 0 < B → 0 < lam →
      (∀ t : ℝ, HasDerivAt (erlangKernel B lam)
        (B * (1 - t / lam) * Real.exp (-(t / lam))) t) ∧
      erlangKernel B lam lam = B * lam * Real.exp (-1) ∧
      (∀ t : ℝ, 0 ≤ t → erlangKernel B lam t ≤ erlangKernel B lam lam)) ∧
    (∀ (S dS ddS : ℝ → ℝ) (τ : ℝ), 0 < τ →
      (∀ t ≥ 0, HasDerivAt S (dS t) t) →
      (∀ t ≥ 0, HasDerivAt dS (ddS t) t) →
      (∀ t ≥ 0, 0 ≤ ddS t + (2 / τ) * dS t + (1 / τ ^ 2) * S t) →
      0 ≤ S 0 → 0 ≤ dS 0 + (1 / τ) * S 0 →
      ∀ t ≥ 0, 0 ≤ dS t + (1 / τ) * S t ∧ 0 ≤ S t) ∧
    (∀ (S dS ddS : ℝ → ℝ) (τ η fmax : ℝ), 0 < τ →
      (∀ t ≥ 0, HasDerivAt S (dS t) t) →
      (∀ t ≥ 0, HasDerivAt dS (ddS t) t) →
      ((∀ t ≥ 0, η ≤ ddS t + (2 / τ) * dS t + (1 / τ ^ 2) * S t) →
        let α := min (dS 0 + (1 / τ) * S 0) (τ * η)
        ∀ t ≥ 0, α ≤ dS t + (1 / τ) * S t ∧ min (S 0) (τ * α) ≤ S t) ∧
      ((∀ t ≥ 0, ddS t + (2 / τ) * dS t + (1 / τ ^ 2) * S t ≤ fmax) →
        ∀ t ≥ 0, S t ≤ max (S 0) (τ * max (dS 0 + (1 / τ) * S 0) (τ * fmax)))) ∧
    (∀ (S dS ddS : ℝ → ℝ) (τ t3 : ℝ), 0 < τ →
      (∀ t ≥ t3, HasDerivAt S (dS t) t) →
      (∀ t ≥ t3, HasDerivAt dS (ddS t) t) →
      (∀ t ≥ t3, ddS t + (2 / τ) * dS t + (1 / τ ^ 2) * S t ≤ 0) →
      ∀ t ≥ t3,
        S t ≤ (S t3 + (dS t3 + (1 / τ) * S t3) * (t - t3)) * Real.exp (-((t - t3) / τ))) ∧
    (∀ (S0 St2 c t2 τ : ℝ), 0 < τ → 0 < t2 → St2 < S0 → S0 < c →
      St2 < (S0 - c) * Real.exp (-(t2 / τ)) + c) ∧
    (∀ {nE nI : ℕ} (ΔEE : Fin nE → Fin nE → ℝ) (ΔEI : Fin nE → Fin nI → ℝ)
      (fp sEbar sIbar : ℝ),
      ∑ i : Fin nE, ∑ j : Fin nE, ΔEE i j = 0 →
      ∑ i : Fin nE, ∑ k : Fin nI, ΔEI i k = 0 →
      ∑ i : Fin nE, fp * (sEbar * (∑ j : Fin nE, ΔEE i j) +
        sIbar * (∑ k : Fin nI, ΔEI i k)) = 0) ∧
    (∀ (p : MeanFieldParams) (sE sI : ℝ),
      let p2 : MeanFieldParams := { p with
        lamE := p.lamE ^ 2, lamI := p.lamI ^ 2,
        hlamE := sq_pos_of_pos p.hlamE, hlamI := sq_pos_of_pos p.hlamI }
      (sigmoid p.fmax p.γ (p.a * sE - p.b * sI + p.vE) - (1 / p.lamE ^ 2) * sE = 0 ∧
       sigmoid p.fmax p.γ (p.c * sE - p.d * sI + p.vI) - (1 / p.lamI ^ 2) * sI = 0) ↔
      IsMeanFieldEq p2 sE sI) ∧
    (∀ {m : ℕ} (L Atilde : Matrix (Fin m) (Fin m) ℝ)
      (Phat Qhat Rhat : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ)
      (Shat dShat fhat : Fin m ⊕ Fin m → ℝ),
      Phat.transpose = Phat →
      dShat = -(Matrix.mulVec (gammaBlock L) Shat) + fhat →
      0 ≤ quadForm Qhat Shat -
        2 * (∑ i, Shat i * Matrix.mulVec Phat fhat i) + quadForm Rhat fhat →
      quadForm Rhat fhat ≤
        quadForm ((aHatBlock Atilde).transpose * Rhat * aHatBlock Atilde) Shat →
      2 * (∑ i, Shat i * Matrix.mulVec Phat dShat i) ≤
        -quadForm (thm4OmegaCorr Phat Qhat Rhat L Atilde) Shat) ∧
    (∀ (nE q : ℕ), 0 < q → nE ≠ nE + q) ∧
    (∀ ell : ℝ, 0 < ell →
      let G := scalarSecondOrderGamma ell
      let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
      (I2 * G + G * I2) 0 1 = -2 ∧ (I2 * G + G * I2) 1 0 = 2 * ell ^ 2 ∧
      (I2 * G + G * I2) 0 1 ≠ (I2 * G + G * I2) 1 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B lam hB hlam
    refine ⟨?_, ?_, ?_⟩
    · intro t
      unfold erlangKernel
      have h1 : HasDerivAt (fun u => B * u) B t := by
        simpa using (hasDerivAt_id t).const_mul B
      have h2 : HasDerivAt (fun u => Real.exp (-(u / lam)))
          (Real.exp (-(t / lam)) * -(1 / lam)) t := by
        have hlin : HasDerivAt (fun u : ℝ => -(u / lam)) (-(1 / lam)) t :=
          ((hasDerivAt_id t).div_const lam).neg.congr_deriv (by ring)
        exact hlin.exp.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by field_simp [hlam.ne']; ring)
    · unfold erlangKernel
      rw [div_self hlam.ne']
    · intro t ht
      unfold erlangKernel
      rw [div_self hlam.ne']
      have h1 : t / lam ≤ Real.exp (t / lam - 1) := by
        linarith [Real.add_one_le_exp (t / lam - 1)]
      have h2 : Real.exp (t / lam - 1) = Real.exp (t / lam) * Real.exp (-1) := by
        rw [← Real.exp_add]; ring_nf
      rw [h2] at h1
      have h3 : (t / lam) * Real.exp (-(t / lam)) ≤ Real.exp (-1) := by
        have hpos : 0 < Real.exp (-(t / lam)) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
        have hcancel : Real.exp (t / lam) * Real.exp (-1) * Real.exp (-(t / lam)) = Real.exp (-1) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        linarith
      have hBlam : 0 < B * lam := mul_pos hB hlam
      have h4 := mul_le_mul_of_nonneg_left h3 hBlam.le
      have hrew : B * lam * (t / lam * Real.exp (-(t / lam))) =
          B * t * Real.exp (-(t / lam)) := by
        field_simp [hlam.ne']
      linarith
  · intro S dS ddS τ hτ hd1 hd2 hineq hS0 hu0 t ht
    let u : ℝ → ℝ := fun s => dS s + (1 / τ) * S s
    let u' : ℝ → ℝ := fun s => ddS s + (1 / τ) * dS s
    have hu_lo := firstOrder_lower_envelope (y := u) (y' := u') (a := 1 / τ) (c := 0) (t0 := 0)
      (one_div_pos.mpr hτ)
      (fun s hs => (hasDerivAt_secondOrder_aux (hd1 s hs) (hd2 s hs)).1)
      (fun s hs => by
        have heq := (hasDerivAt_secondOrder_aux (τ := τ) (hd1 s hs) (hd2 s hs)).2
        dsimp only [u, u']; linarith [heq, hineq s hs])
    have hu_nn : ∀ s ≥ 0, 0 ≤ u s := fun s hs => by
      have h := hu_lo s hs
      rw [zero_div, sub_zero, add_zero] at h
      exact le_trans (mul_nonneg hu0 (Real.exp_pos _).le) h
    have hS_lo := firstOrder_lower_envelope (y := S) (y' := dS) (a := 1 / τ) (c := 0) (t0 := 0)
      (one_div_pos.mpr hτ) hd1 (fun s hs => hu_nn s hs) t ht
    rw [zero_div, sub_zero, add_zero] at hS_lo
    exact ⟨hu_nn t ht, le_trans (mul_nonneg hS0 (Real.exp_pos _).le) hS_lo⟩
  · intro S dS ddS τ η fmax hτ hd1 hd2
    let u : ℝ → ℝ := fun s => dS s + (1 / τ) * S s
    let u' : ℝ → ℝ := fun s => ddS s + (1 / τ) * dS s
    constructor
    · intro hineq
      dsimp only
      set α := min (dS 0 + (1 / τ) * S 0) (τ * η)
      have hu_lo := firstOrder_lower_envelope (y := u) (y' := u') (a := 1 / τ) (c := η) (t0 := 0)
        (one_div_pos.mpr hτ)
        (fun s hs => (hasDerivAt_secondOrder_aux (hd1 s hs) (hd2 s hs)).1)
        (fun s hs => by
          have heq := (hasDerivAt_secondOrder_aux (τ := τ) (hd1 s hs) (hd2 s hs)).2
          dsimp only [u, u']; linarith [heq, hineq s hs])
      have hu_ge : ∀ s ≥ 0, α ≤ u s := fun s hs => by
        have h := hu_lo s hs
        have hdiv : η / (1 / τ) = τ * η := by field_simp [hτ.ne']
        rw [hdiv] at h
        have hw0 : 0 ≤ Real.exp (-(1 / τ * (s - 0))) := (Real.exp_pos _).le
        have hw1 : Real.exp (-(1 / τ * (s - 0))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (one_div_pos.mpr hτ).le (by linarith)))
        exact le_trans (min_le_convex_comb hw0 hw1) h
      have hS_lo := firstOrder_lower_envelope (y := S) (y' := dS) (a := 1 / τ) (c := α) (t0 := 0)
        (one_div_pos.mpr hτ) hd1 (fun s hs => hu_ge s hs)
      intro t ht
      refine ⟨hu_ge t ht, ?_⟩
      have h := hS_lo t ht
      have hdiv : α / (1 / τ) = τ * α := by field_simp [hτ.ne']
      rw [hdiv] at h
      have hw0 : 0 ≤ Real.exp (-(1 / τ * (t - 0))) := (Real.exp_pos _).le
      have hw1 : Real.exp (-(1 / τ * (t - 0))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (one_div_pos.mpr hτ).le (by linarith)))
      exact le_trans (min_le_convex_comb hw0 hw1) h
    · intro hineq
      set β := max (dS 0 + (1 / τ) * S 0) (τ * fmax)
      have hu_hi := firstOrder_upper_envelope (y := u) (y' := u') (a := 1 / τ) (c := fmax) (t0 := 0)
        (one_div_pos.mpr hτ)
        (fun s hs => (hasDerivAt_secondOrder_aux (hd1 s hs) (hd2 s hs)).1)
        (fun s hs => by
          have heq := (hasDerivAt_secondOrder_aux (τ := τ) (hd1 s hs) (hd2 s hs)).2
          dsimp only [u, u']; linarith [heq, hineq s hs])
      have hu_le : ∀ s ≥ 0, u s ≤ β := fun s hs => by
        have h := hu_hi s hs
        have hdiv : fmax / (1 / τ) = τ * fmax := by field_simp [hτ.ne']
        rw [hdiv] at h
        have hw0 : 0 ≤ Real.exp (-(1 / τ * (s - 0))) := (Real.exp_pos _).le
        have hw1 : Real.exp (-(1 / τ * (s - 0))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (one_div_pos.mpr hτ).le (by linarith)))
        exact le_trans h (convex_comb_le_max hw0 hw1)
      have hS_hi := firstOrder_upper_envelope (y := S) (y' := dS) (a := 1 / τ) (c := β) (t0 := 0)
        (one_div_pos.mpr hτ) hd1 (fun s hs => hu_le s hs)
      intro t ht
      have h := hS_hi t ht
      have hdiv : β / (1 / τ) = τ * β := by field_simp [hτ.ne']
      rw [hdiv] at h
      have hw0 : 0 ≤ Real.exp (-(1 / τ * (t - 0))) := (Real.exp_pos _).le
      have hw1 : Real.exp (-(1 / τ * (t - 0))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (one_div_pos.mpr hτ).le (by linarith)))
      exact le_trans h (convex_comb_le_max hw0 hw1)
  · intro S dS ddS τ t3 hτ hd1 hd2 hineq t ht
    let u : ℝ → ℝ := fun s => dS s + (1 / τ) * S s
    let u' : ℝ → ℝ := fun s => ddS s + (1 / τ) * dS s
    have hu_hi := firstOrder_upper_envelope (y := u) (y' := u') (a := 1 / τ) (c := 0) (t0 := t3)
      (one_div_pos.mpr hτ)
      (fun s hs => (hasDerivAt_secondOrder_aux (hd1 s hs) (hd2 s hs)).1)
      (fun s hs => by
        have heq := (hasDerivAt_secondOrder_aux (τ := τ) (hd1 s hs) (hd2 s hs)).2
        dsimp only [u, u']; linarith [heq, hineq s hs])
    -- Now `g(s) = exp(s / tau) * S(s)` has derivative `exp(s / tau) * u(s) <= exp(t3 / tau) * u(t3)`.
    let g : ℝ → ℝ := fun s => Real.exp (s / τ) * S s - Real.exp (t3 / τ) * u t3 * (s - t3)
    have hg_deriv : ∀ s ≥ t3,
        HasDerivAt g (Real.exp (s / τ) * u s - Real.exp (t3 / τ) * u t3) s := by
      intro s hs
      have h1 : HasDerivAt (fun r => Real.exp (r / τ)) (Real.exp (s / τ) * (1 / τ)) s := by
        have hlin : HasDerivAt (fun r => r / τ) (1 / τ) s := by
          simpa [one_div] using (hasDerivAt_id s).div_const τ
        simpa [mul_comm] using hlin.exp
      have h2 := h1.mul (hd1 s hs)
      have h3 : HasDerivAt (fun r => Real.exp (t3 / τ) * u t3 * (r - t3))
          (Real.exp (t3 / τ) * u t3) s := by
        simpa using ((hasDerivAt_id s).sub_const t3).const_mul (Real.exp (t3 / τ) * u t3)
      exact (h2.sub h3).congr_deriv (by dsimp only [u]; ring)
    have hanti : AntitoneOn g (Set.Ici t3) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici t3)
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ≥ t3 := interior_subset hs
        rw [(hg_deriv s hs').deriv]
        have hu_s := hu_hi s hs'
        rw [zero_div, sub_zero, add_zero] at hu_s
        have hmul := mul_le_mul_of_nonneg_left hu_s (Real.exp_pos (s / τ)).le
        have hrew : Real.exp (s / τ) * (u t3 * Real.exp (-(1 / τ * (s - t3)))) =
            Real.exp (t3 / τ) * u t3 := by
          calc Real.exp (s / τ) * (u t3 * Real.exp (-(1 / τ * (s - t3))))
              = u t3 * (Real.exp (s / τ) * Real.exp (-(1 / τ * (s - t3)))) := by ring
            _ = u t3 * Real.exp (t3 / τ) := by
                rw [← Real.exp_add]
                congr 2
                field_simp [hτ.ne']
                ring
            _ = Real.exp (t3 / τ) * u t3 := by ring
        linarith
    have hle := hanti (le_refl t3) ht ht
    dsimp only [g] at hle
    simp only [sub_self, mul_zero, sub_zero] at hle
    have hle' : Real.exp (t / τ) * S t ≤
        Real.exp (t3 / τ) * S t3 + Real.exp (t3 / τ) * u t3 * (t - t3) := by linarith
    have hdiv := (le_div_iff₀' (Real.exp_pos (t / τ))).mpr hle'
    have hrew : (Real.exp (t3 / τ) * S t3 + Real.exp (t3 / τ) * u t3 * (t - t3)) /
        Real.exp (t / τ) = (S t3 + u t3 * (t - t3)) * Real.exp (-((t - t3) / τ)) := by
      have hexp : Real.exp (t3 / τ) / Real.exp (t / τ) = Real.exp (-((t - t3) / τ)) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hfac : Real.exp (t3 / τ) * S t3 + Real.exp (t3 / τ) * u t3 * (t - t3) =
          Real.exp (t3 / τ) * (S t3 + u t3 * (t - t3)) := by ring
      rw [hfac, mul_div_right_comm, hexp]
      ring
    linarith
  · intro S0 St2 c t2 τ hτ ht2 hSt2 hS0
    have hexp_lt : Real.exp (-(t2 / τ)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos ht2 hτ))
    have h1 : S0 < (S0 - c) * Real.exp (-(t2 / τ)) + c := by
      have : (S0 - c) * Real.exp (-(t2 / τ)) + c - S0 = (c - S0) * (1 - Real.exp (-(t2 / τ))) := by
        ring
      have hpos : 0 < (c - S0) * (1 - Real.exp (-(t2 / τ))) :=
        mul_pos (sub_pos.mpr hS0) (sub_pos.mpr hexp_lt)
      linarith
    linarith
  · intro nE nI ΔEE ΔEI fp sEbar sIbar hΔEE hΔEI
    have h1 : ∑ i : Fin nE, fp * (sEbar * (∑ j : Fin nE, ΔEE i j) +
        sIbar * (∑ k : Fin nI, ΔEI i k)) =
        fp * (sEbar * (∑ i : Fin nE, ∑ j : Fin nE, ΔEE i j) +
        sIbar * (∑ i : Fin nE, ∑ k : Fin nI, ΔEI i k)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h1, hΔEE, hΔEI]
    ring
  · intro p sE sI
    dsimp only
    unfold IsMeanFieldEq fBar1 fBar2
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> (ring_nf at h1 h2 ⊢; linarith)
  · intro m L Atilde Phat Qhat Rhat Shat dShat fhat hPsymm hode hLMI hf_quad
    set G := gammaBlock L
    have hlin : ∀ i, Matrix.mulVec Phat dShat i =
        -Matrix.mulVec (Phat * G) Shat i + Matrix.mulVec Phat fhat i := by
      intro i
      rw [hode, ← Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.neg_apply]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hsum_split : ∑ i, Shat i * Matrix.mulVec Phat dShat i =
        -(∑ i, Shat i * Matrix.mulVec (Phat * G) Shat i) +
        ∑ i, Shat i * Matrix.mulVec Phat fhat i := by
      simp_rw [hlin, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hPG_sym : quadForm (Phat * G + G.transpose * Phat) Shat =
        2 * ∑ i, Shat i * Matrix.mulVec (Phat * G) Shat i := by
      unfold quadForm
      simp only [Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hsym_GP : ∑ i, Shat i * Matrix.mulVec (G.transpose * Phat) Shat i =
          ∑ i, Shat i * Matrix.mulVec (Phat * G) Shat i := by
        have htr : G.transpose * Phat = (Phat * G).transpose := by
          rw [Matrix.transpose_mul, hPsymm]
        rw [htr]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    have hOm_expand : quadForm (thm4OmegaCorr Phat Qhat Rhat L Atilde) Shat =
        quadForm (Phat * G + G.transpose * Phat) Shat - quadForm Qhat Shat -
        quadForm ((aHatBlock Atilde).transpose * Rhat * aHatBlock Atilde) Shat := by
      unfold thm4OmegaCorr quadForm
      simp only [Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rfl
    linarith
  · intro nE q hq; omega
  · intro ell hell
    dsimp only [scalarSecondOrderGamma]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    refine ⟨by norm_num, by ring, by nlinarith⟩

/-! ### Suite 7: Section 7.2 Published LMI & Equilibrium Audit (Erratum 5), Validated
        Second-Order Lyapunov Family & Clinical Hill Curve (Eqs. 126-128) -/

/-- **Theorem Suite 7 (Eqs. 126-128, Figs. 11-19, Published Erratum 5 & Validated Lyapunov)**:
    Proves:
    (1) **Published Erratum 5 (Section 7.2 Forensic Audit)**:
        - Example 1 (6 neurons, `nE = 3, q = 1`): `nE + q = 4 != 6`, exposing the `6 x 6`
          vs `4 x 4` dimension mismatch in the printed matrices `P, Q, R`;
        - Example 2 (12 neurons, Eq. 126, `nE = 6, q = 3`): with the printed typo
          `R_{33} = 93`, diagonal entry `Omega_{1,1} = -4463/50 < 0`; AND even after
          repairing `R_{33} = 93/100`, diagonal entry `Omega_{9,9} = -201/140 < 0`, proving
          the published `9 x 9` matrices fail `Omega > 0`;
        - Example 3 (8-neuron second-order network, Eq. 127, Figs. 16 & 18):
          (a) rows 5-6 (`I_1, I_2`) have `A^II_2 = 0`, so `(-B w_hat)_5 = 0 < 2/100 = v_th5`,
              violating Theorem 4's threshold hypothesis;
          (b) for Fig. 16 (`lamI = 3/10, v_th = 2/100`, ReLU), `S^I_1 = S^I_2 = 9/5450 > 0`
              is an exact strictly positive steady state, refuting the paper's claim that
              `I_1, I_2` converge to zero;
          (c) for Fig. 18 (`L^I = (1/5) I_4, v_th = 12/100, f_max = 1/2`, saturated ReLU),
              `(S^I_1, S^I_2) = (0, 3)` is an exact asymmetric equilibrium with `|0 - 3| = 3`,
              refuting full `(S^E, S^I_1)` partial synchronization under Theorem 5;
          (d) the printed `12 x 12` matrices `(P_hat, Q_hat, R_hat)` have negative diagonal
              entry `Omega_hat_{7,7} = -488/25 < 0`, proving `Omega_hat` is not positive
              definite;
    (2) **Validated Closed-Form Second-Order Lyapunov Family**: for every `ell > 0`,
        `P(ell) = [[3 ell^2, ell], [ell, 1]]` is symmetric, strictly positive definite
        (`det P = 2 ell^2 > 0`, `v^T P v > 0` for all `v != 0`), and solves the exact
        diagonal Lyapunov equation `P(ell) Gamma(ell) + Gamma(ell)^T P(ell) = diag(2 ell^3, 2 ell)`;
    (3) **Clinical Hill Anesthetic Concentration-Response Law (Eq. 128)**: strict `(0, 1)`
        range, `P(C_50) = 1/2`, strict monotonicity in `C > 0`, exact derivative and midpoint
        steepness `C_50 * P'(C_50) = gamma / 4` lying in `[3/2, 5]` for the clinical range
        `gamma in [6, 20]`. -/
theorem solution_section7_lmi_and_equilibrium_erratum5 :
    ((3 : ℕ) + 1 ≠ 6) ∧
    (2 * (24 / 100 : ℝ) * 20 - 145 / 100 -
        (63 / 100 + 93 + 84 / 100 + 63 / 100 + 80 / 100 + 151 / 100) = -(4463 / 50)) ∧
    (2 * (107 / 100 : ℝ) * (20 / 7) - 186 / 100 -
        (63 / 100 + 63 / 100 + 93 / 100 + 63 / 100 + 151 / 100 + 136 / 100) = -(201 / 140)) ∧
    ((0 : ℝ) < 2 / 100 ∧
      let sStar : ℝ := 9 / 5450
      0 < sStar ∧
      -((10 / 3 : ℝ) ^ 2) * sStar + reluAct (-sStar + 2 / 100) = 0 ∧
      -((1 / 5 : ℝ) ^ 2) * (0 : ℝ) + satAct (1 / 2) (-(3 : ℝ) + 12 / 100) = 0 ∧
      -((1 / 5 : ℝ) ^ 2) * (3 : ℝ) + satAct (1 / 2) (-(0 : ℝ) + 12 / 100) = 0 ∧
      |(0 : ℝ) - 3| = 3 ∧
      -2 * (11 / 100 : ℝ) + 4 * 20 * (19 / 100) - 345 / 10 = -(488 / 25)) ∧
    (∀ ell : ℝ, 0 < ell →
      let P := validatedSecondOrderP ell
      let G := scalarSecondOrderGamma ell
      P.transpose = P ∧
      P 0 0 * P 1 1 - P 0 1 * P 1 0 = 2 * ell ^ 2 ∧
      (∀ v : Fin 2 → ℝ, v ≠ 0 → 0 < quadForm P v) ∧
      P * G + G.transpose * P = Matrix.diagonal ![2 * ell ^ 3, 2 * ell]) ∧
    (∀ C50 γ : ℝ, 0 < C50 → 0 < γ →
      (∀ C : ℝ, 0 < C → 0 < hillResponse C50 γ C ∧ hillResponse C50 γ C < 1) ∧
      hillResponse C50 γ C50 = 1 / 2 ∧
      StrictMonoOn (hillResponse C50 γ) (Set.Ioi 0) ∧
      (∀ C : ℝ, 0 < C →
        HasDerivAt (hillResponse C50 γ)
          (γ * C50 ^ γ * C ^ (γ - 1) / (C50 ^ γ + C ^ γ) ^ 2) C) ∧
      C50 * (γ * C50 ^ γ * C50 ^ (γ - 1) / (C50 ^ γ + C50 ^ γ) ^ 2) = γ / 4 ∧
      (6 ≤ γ → γ ≤ 20 → 3 / 2 ≤ γ / 4 ∧ γ / 4 ≤ 5)) := by
  refine ⟨by decide, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, by norm_num, by norm_num⟩
    · unfold reluAct; norm_num
    · unfold satAct; norm_num
    · unfold satAct; norm_num
  · intro ell hell
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [validatedSecondOrderP, Matrix.transpose_apply]
    · simp [validatedSecondOrderP]; ring
    · intro v hv
      have hquad : quadForm (validatedSecondOrderP ell) v =
          2 * ell ^ 2 * (v 0) ^ 2 + (ell * v 0 + v 1) ^ 2 := by
        unfold quadForm validatedSecondOrderP
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
        ring
      rw [hquad]
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro hv1
          apply hv
          ext i
          fin_cases i
          · exact h0
          · exact hv1
        rw [h0]
        have hpos : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
        nlinarith
      · have hpos : 0 < 2 * ell ^ 2 * (v 0) ^ 2 := by positivity
        nlinarith [sq_nonneg (ell * v 0 + v 1)]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [validatedSecondOrderP, scalarSecondOrderGamma, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Matrix.diagonal] <;> ring
  · intro C50 γ hC50 hγ
    have hC50_pow : 0 < C50 ^ γ := Real.rpow_pos_of_pos hC50 γ
    have hderiv : ∀ C : ℝ, 0 < C →
        HasDerivAt (hillResponse C50 γ)
          (γ * C50 ^ γ * C ^ (γ - 1) / (C50 ^ γ + C ^ γ) ^ 2) C := by
      intro C hC
      have hpow : HasDerivAt (fun u : ℝ => u ^ γ) (γ * C ^ (γ - 1)) C :=
        Real.hasDerivAt_rpow_const (Or.inl hC.ne')
      have hden : HasDerivAt (fun u : ℝ => C50 ^ γ + u ^ γ) (γ * C ^ (γ - 1)) C := by
        simpa using hpow.const_add (C50 ^ γ)
      have hden_pos : 0 < C50 ^ γ + C ^ γ := add_pos hC50_pow (Real.rpow_pos_of_pos hC γ)
      have hq := hpow.div hden hden_pos.ne'
      exact hq.congr_deriv (by field_simp [hden_pos.ne']; ring)
    refine ⟨?_, ?_, ?_, hderiv, ?_, ?_⟩
    · intro C hC
      unfold hillResponse
      have hCp : 0 < C ^ γ := Real.rpow_pos_of_pos hC γ
      have hden : 0 < C50 ^ γ + C ^ γ := add_pos hC50_pow hCp
      exact ⟨div_pos hCp hden, (div_lt_one hden).mpr (by linarith)⟩
    · unfold hillResponse
      have hne : C50 ^ γ + C50 ^ γ ≠ 0 := by linarith
      field_simp [hne]
      ring
    · apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      · exact fun C hC => (hderiv C hC).continuousAt.continuousWithinAt
      · intro C hC
        have hC' : 0 < C := interior_subset hC
        rw [(hderiv C hC').deriv]
        have hCp1 : 0 < C ^ (γ - 1) := Real.rpow_pos_of_pos hC' (γ - 1)
        have hden : 0 < (C50 ^ γ + C ^ γ) ^ 2 :=
          sq_pos_of_pos (add_pos hC50_pow (Real.rpow_pos_of_pos hC' γ))
        exact div_pos (mul_pos (mul_pos hγ hC50_pow) hCp1) hden
    · have hpow_mul : C50 * C50 ^ (γ - 1) = C50 ^ γ := by
        conv_lhs => arg 1; rw [← Real.rpow_one C50]
        rw [← Real.rpow_add hC50]
        congr 1; ring
      have hne : (C50 ^ γ + C50 ^ γ) ^ 2 ≠ 0 := by positivity
      calc C50 * (γ * C50 ^ γ * C50 ^ (γ - 1) / (C50 ^ γ + C50 ^ γ) ^ 2)
          = γ * C50 ^ γ * (C50 * C50 ^ (γ - 1)) / (C50 ^ γ + C50 ^ γ) ^ 2 := by ring
        _ = γ * C50 ^ γ * C50 ^ γ / (C50 ^ γ + C50 ^ γ) ^ 2 := by rw [hpow_mul]
        _ = γ / 4 := by field_simp [hne, hC50_pow.ne']; ring
    · intro h6 h20; constructor <;> linarith

end

end BioProblems.AnesthesiaNeuralFieldConsciousness
