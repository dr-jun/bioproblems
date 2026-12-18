import Mathlib

/- Vilela, Fassoni & Neves, Math Biosci 2025, DOI 10.1016/j.mbs.2025.109504.
   Cycle stability conjecture, §3.3. The companion interval certificate
   evaluates the flows and their variational equations. This file states
   the interface in terms of row bounds along every line segment. -/
namespace BioProblems.Statements.AdaptiveCycleReversal

noncomputable section
open Metric Set Filter Topology

abbrev State := ℝ × ℝ

def path (u v : State) (t : ℝ) : State :=
  (u.1 + t * (v.1-u.1), u.2 + t * (v.2-u.2))

/-- The two partials at a point of the segment satisfy rule.
    Quantification includes every initial state in the closed square. -/
def Row (f : State → ℝ) (c : State) (r : ℝ) (rule : ℝ → ℝ → Prop) : Prop :=
  ∀ u ∈ closedBall c r, ∀ v ∈ closedBall c r, ∀ t ∈ Icc (0:ℝ) 1,
    ∃ a b : ℝ, rule a b ∧
      HasDerivAt (fun s => f (path u v s)) (a*(v.1-u.1)+b*(v.2-u.2)) t

def Small (a b : ℝ) : Prop := |a| + |b| ≤ 49/50

def Trap (F : State → State) (c : State) (r : ℝ) : Prop :=
  dist (F c) c ≤ r/1000 ∧
  Row (fun x => (F x).1) c r Small ∧ Row (fun x => (F x).2) c r Small

def Expands (F : State → State) (c : State) (r d : ℝ) : Prop :=
  Row (fun x => (F x).1) c r (fun a b => 0 ≤ a ∧ b ≤ 0 ∧ 51/50 ≤ a - d*b) ∧
  Row (fun x => (F x).2) c r (fun a b => a ≤ 0 ∧ 0 ≤ b ∧ d*(51/50) ≤ d*b - a)

/-- Arbitrarily small perturbations exit a fixed neighborhood. -/
def Unstable (F : State → State) (p : State) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ y : State, dist y p < δ ∧
    ∃ n : ℕ, ε < dist (F^[n] y) p

def Attracts (F : State → State) (p : State) : Prop :=
  (¬ Unstable F p) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y : State, dist y p < δ →
    Tendsto (fun n : ℕ => F^[n] y) atTop (𝓝 p)

/-- Newton-like map for B, never used in place of P to test stability. -/
def pre (P : State → State) (x : State) : State :=
  (x.1 - 8.925*((P x).1-x.1) + 5.723*((P x).2-x.2),
   x.2 + 2.556*((P x).1-x.1) - 0.438*((P x).2-x.2))

/-- Values are rates multiplied by phase duration, then capacities and
    competition coefficients. The sum is period times the mean field. -/
def phase (r s k l a b : ℝ) (p : State) : State :=
  (r*p.1*(1-(p.1+a*p.2)/k), s*p.2*(1-(b*p.1+p.2)/l))

def avgA (p : State) : State :=
  (3:ℝ)⁻¹ • (phase 3.1 2.6 7.2 4 0.4 0.3 p +
    phase 0.1 1 1.2 4 0.4 0.3 p + phase 0.3 0.4 0.9 1.5 2.6 3 p)

def avgB (p : State) : State :=
  (22:ℝ)⁻¹ • (phase 1.1 2.6 8.9 8.9 1.1 2.2 p +
    phase 0.4 0.8 2.5 8.9 1.1 1.8 p + phase 0.4 1 2 0.8 1.3 0.2 p)

def eqA : State := (5550/4289,9615/4289)
def eqB : State := (3305549/1053014,4922145/7371098)

theorem nonvacuous :
    0 < eqA.1 ∧ 0 < eqA.2 ∧ avgA eqA = 0 ∧
    0 < eqB.1 ∧ 0 < eqB.2 ∧ avgB eqB = 0 ∧
    (0:ℝ) < 1/10^14 ∧ (-8.925:ℝ)*(-0.438)-5.723*2.556 ≠ 0 := by
  norm_num [eqA, eqB, avgA, avgB, phase, Prod.ext_iff]

end
end BioProblems.Statements.AdaptiveCycleReversal
