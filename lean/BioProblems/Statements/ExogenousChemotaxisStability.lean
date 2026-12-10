import Mathlib

/-!
# Exponential Energy Decay for Exogenous Bacterial Chemotaxis with Physical Boundary Conditions

Source: https://arxiv.org/abs/2101.07405 (Hong & Wang, system (1.4) and Remark 2.1)
Seed attribution: Adapted from Left-to-Solve (`arxiv-2101.07405`, statement authored by @dr-jun,
Apache-2.0) with added non-vacuity witness.
-/

namespace BioProblems.Statements.ExogenousChemotaxisStability

abbrev I := Set.Icc (0 : ℝ) 1

structure Profile (D : ℝ) where
  U : ℝ → ℝ
  V : ℝ → ℝ
  W : ℝ → ℝ
  Vx : ℝ → ℝ
  uCont : Continuous U
  vCont : Continuous V
  wCont : Continuous W
  vxCont : Continuous Vx
  pos : ∀ x ∈ I, 0 < U x ∧ 0 < V x
  inverse : ∀ x ∈ I, W x * U x = 1
  weightD : ∀ x ∈ I, HasDerivAt W (-Vx x * W x) x
  signalD : ∀ x ∈ I, HasDerivAt V (Vx x) x
  signalDD : ∀ x ∈ I, HasDerivAt Vx (U x * V x / D) x

structure Perturbation where
  val : ℝ → ℝ → ℝ
  dx : ℝ → ℝ → ℝ
  dxx : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  c : Continuous (Function.uncurry val)
  cx : Continuous (Function.uncurry dx)
  cxx : Continuous (Function.uncurry dxx)
  ct : Continuous (Function.uncurry dt)
  spaceD : ∀ t x, x ∈ I → HasDerivAt (val t) (dx t x) x
  spaceDD : ∀ t x, x ∈ I → HasDerivAt (dx t) (dxx t x) x
  timeD : ∀ t x, x ∈ I → HasDerivAt (fun s => val s x) (dt t x) t

noncomputable def energy {D : ℝ} (p : Profile D) (f z : Perturbation) (t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (p.W x * f.val t x ^ 2 + p.V x * z.val t x ^ 2) / 2

/-- Weighted `L²` energy decays exponentially at rate `m / K` under both the linearized (`s = 0`)
and small-amplitude nonlinear (`s = 1`) exogenous chemotaxis dynamics with unequal Dirichlet boundaries. -/
def Target : Prop :=
  ∀ (D T s m K : ℝ) (p : Profile D) (f z : Perturbation),
    0 < D → 0 < m → 0 < K →
    (∀ x ∈ I, m ≤ p.W x ∧ m ≤ D * p.V x ∧
      m ≤ p.U x * p.V x / 2 ∧ p.W x ≤ K ∧ p.V x ≤ K) →
    (∀ t ∈ Set.Icc 0 T, f.val t 0 = 0 ∧ f.val t 1 = 0 ∧
      z.val t 0 = 0 ∧ z.val t 1 = 0) →
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ I,
      f.dt t x = f.dxx t x - p.Vx x * f.dx t x -
        (p.U x + s * f.dx t x) * (p.Vx x * z.val t x + p.V x * z.dx t x) ∧
      p.V x * z.dt t x = D * p.V x * z.dxx t x + 2 * D * p.Vx x * z.dx t x -
        p.V x * f.dx t x * (1 + s * z.val t x)) →
    (∀ t ∈ Set.Icc 0 T, ∀ x ∈ I,
      |s * p.W x * f.val t x * p.V x| ≤ m / 4 ∧
      |s * p.W x * f.val t x * p.Vx x| ≤ m / 4 ∧ |s * p.V x * f.dx t x| ≤ m / 4) →
    ∀ t ∈ Set.Icc 0 T, energy p f z t ≤ Real.exp (-(m / K) * t) * energy p f z 0

/-- Non-vacuity witness: nontrivial smooth Dirichlet perturbation `sin(π x)` on `[0, 1]`. -/
theorem nonvacuous :
    ∃ f : Perturbation,
      (∀ t : ℝ, f.val t 0 = 0 ∧ f.val t 1 = 0) ∧ f.val 0 (1 / 2) = 1 := by
  refine ⟨{
    val := fun _ x => Real.sin (Real.pi * x)
    dx := fun _ x => Real.pi * Real.cos (Real.pi * x)
    dxx := fun _ x => -(Real.pi ^ 2) * Real.sin (Real.pi * x)
    dt := fun _ _ => 0
    c := by
      change Continuous (fun p : ℝ × ℝ => Real.sin (Real.pi * p.2))
      fun_prop
    cx := by
      change Continuous (fun p : ℝ × ℝ => Real.pi * Real.cos (Real.pi * p.2))
      fun_prop
    cxx := by
      change Continuous (fun p : ℝ × ℝ => -(Real.pi ^ 2) * Real.sin (Real.pi * p.2))
      fun_prop
    ct := by
      change Continuous (fun _ : ℝ × ℝ => (0 : ℝ))
      fun_prop
    spaceD := fun _ x _ => by
      have hlin : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id' x).const_mul Real.pi
      have hcomp : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y)) (Real.cos (Real.pi * x) * Real.pi) x :=
        (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
      exact hcomp.congr_deriv (by ring)
    spaceDD := fun _ x _ => by
      have hlin : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id' x).const_mul Real.pi
      have hcos : HasDerivAt (fun y : ℝ => Real.pi * Real.cos (Real.pi * y))
          (Real.pi * (-Real.sin (Real.pi * x) * Real.pi)) x :=
        ((Real.hasDerivAt_cos (Real.pi * x)).comp x hlin).const_mul Real.pi
      exact hcos.congr_deriv (by ring)
    timeD := fun t _ _ => hasDerivAt_const t _
  }, fun _ => ⟨by simp, by simp [Real.sin_pi]⟩, by
    dsimp only
    have : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]⟩

end BioProblems.Statements.ExogenousChemotaxisStability
