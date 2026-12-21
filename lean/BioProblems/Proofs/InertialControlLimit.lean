import BioProblems.Statements.InertialControlLimit
open BioProblems.Statements.InertialControlLimit

namespace BioProblems.Proofs.InertialControlLimit

/- cost, ss1–ss5, uad, Existence and approximation of optimal controls, Convergence of the adjoint state variables
   https://arxiv.org/src/2610.04380 -/

open Filter Topology
theorem solution_selection (cost ref opt d err : ℝ) (lo : opt-err ≤ cost)
    (hi : ref ≤ opt+err) (minimal : adapted cost d ≤ adapted ref 0) :
    d^2 ≤ 4*err := by
  unfold adapted at minimal
  linarith

theorem solution_strong (cost ref d : ℕ → ℝ) (opt : ℝ)
    (lo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, opt-ε ≤ cost n)
    (hi : Tendsto ref atTop (𝓝 opt))
    (mn : ∀ n, adapted (cost n) (d n) ≤ adapted (ref n) 0) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε^2/8 := by positivity
  filter_upwards [lo (ε^2/8) hp, hi.eventually (gt_mem_nhds
    (show opt < opt+ε^2/8 by linarith))] with n hn hr
  have t := solution_selection _ _ opt _ (ε^2/8) hn (le_of_lt hr) (mn n)
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> nlinarith

theorem solution_sign_jump (x : ℝ) (hx : 0 < x) :
    signGraph x 1 ∧ signGraph (-x) (-1) ∧ ¬ signGraph x 0 := by
  simp [signGraph, abs_of_pos hx, hx.ne]

theorem solution_closed_graph (u g : ℕ → ℝ) (x y : ℝ)
    (hu : Tendsto u atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (h : ∀ n, signGraph (u n) (g n)) : signGraph x y := by
  exact ⟨le_of_tendsto hg.abs (Eventually.of_forall fun n => (h n).1),
    tendsto_nhds_unique (hg.mul hu) (hu.abs.congr' (Eventually.of_forall fun n => (h n).2.symm))⟩

theorem solution_no_uniform_laplacian (M : ℝ)
    (pair : ℕ → ℕ → ℝ)
    (limit : ∀ n : ℕ, Tendsto (pair n) atTop (𝓝 (1:ℝ))) :
    ¬ (∀ n j : ℕ, pair n j ≤ M / (n+1 : ℝ)) := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt M
  have h1 : 1 ≤ M / (n+1 : ℝ) := le_of_tendsto (limit n) (Eventually.of_forall (h n))
  have h2 := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp h1
  linarith

theorem solution_parabolic_estimate (x y f : ℝ) (h : x+y=f) :
    x^2+y^2 + 2*x*y = f^2 := by
  rw [← h]
  ring

end BioProblems.Proofs.InertialControlLimit
