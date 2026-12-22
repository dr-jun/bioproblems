import BioProblems.Statements.ColistinWindowProjection
open BioProblems.Statements.ColistinWindowProjection

namespace BioProblems.Proofs.ColistinWindowProjection

/- PMC8217983 · Eqs. (1)–(12), (20)–(23), Table 1, Constraints in drug administration · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217983/ -/
open scoped RealInnerProductSpace

theorem solution_sign (u d c x y : ℝ) :
    printed u d c x y - central u d c x y = 2*c*x ∧
    central u d c x y = u - (d+c)*x + d*y := by
  unfold printed central
  constructor <;> ring

theorem solution_wrong_balance :
    printed 0 1 1 1 0 = 0 ∧ central 0 1 1 1 0 = -2 := by
  norm_num [printed, central]

theorem solution_saddle (j r w : ℝ) (hr : r ≠ 0) :
    lag j r (w-r) < lag j r w ∧ ∀ z : ℝ, lag j 0 z = j := by
  unfold lag
  exact ⟨by nlinarith [sq_pos_of_ne_zero hr], fun z => by ring⟩

theorem solution_counter_lag : lag 0 1 (-1) < lag 0 0 0 := by
  norm_num [lag]

theorem solution_strict_min {U H : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : U →ₗ[ℝ] H) (inj : Function.Injective K) (u v : U) (target : H)
    (hv : v ≠ u) (h : 0 ≤ ⟪K u - target, K (v-u)⟫) :
    ‖K u - target‖ ^ 2 < ‖K v - target‖ ^ 2 := by
  have hp : 0 < ‖K (v-u)‖ ^ 2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    rw [map_sub]
    exact sub_ne_zero.mpr (fun he => hv (inj he))
  have e : K v - target = K u - target + K (v-u) := by rw [map_sub]; abel
  rw [e, norm_add_sq_real]
  linarith

theorem solution_window_step (e l : ℝ) (he : 0 < e) (hl : 0 < l)
    (h : e*l < 2) : |1-e*l| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith

theorem solution_unattained (T m : ℝ) (ht : 0 < T) (hm : 0 < m)
    (approx : ∀ ε : ℝ, 0 < ε → ε < T → m ≤ 2*ε) : False := by
  have hp : 0 < min (T/2) (m/4) := by positivity
  have h1 := min_le_left (T/2) (m/4)
  have h2 := min_le_right (T/2) (m/4)
  linarith [approx _ hp (by linarith)]

end BioProblems.Proofs.ColistinWindowProjection
