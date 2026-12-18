import Mathlib

namespace BioProblems.Statements.CombinationControlAffine

noncomputable section

/-! Ledzewicz & Schättler, PMC10834764, (1)–(4) and Results after Fig. 3.
The normal minimization Hamiltonian at fixed state and costate.
The unit box is the normalization in the examples. -/

structure Data where
  x : ℝ
  y : ℝ
  z : ℝ
  ξ : ℝ
  cap : ℝ
  θ : ℝ
  α : ℝ
  a : ℝ
  b : ℝ
  γ : ℝ
  δ : ℝ
  κ : ℝ
  ν : ℝ
  σ : ℝ
  ψ : ℝ
  μ : ℝ
  A : ℝ
  B : ℝ
  C : ℝ
  p : ℝ
  q : ℝ
  r : ℝ

def H (d : Data) (u v : ℝ) :=
  d.A*u+d.B*v+d.C +
  d.p*(d.ξ*d.x*(1-d.x/d.cap)-d.θ*d.x*d.y-d.α*d.x*u) +
  d.q*(d.a*(1-d.b*d.x)*d.y*d.z+d.γ-d.δ*d.y-d.κ*d.y*u+d.ν*d.y*v) +
  d.r*(d.σ*d.x+d.ψ*d.x*u-d.μ*d.z)

def su (d : Data) := d.A-d.p*d.α*d.x-d.q*d.κ*d.y+d.r*d.ψ*d.x
def sv (d : Data) := d.B+d.q*d.ν*d.y

def selects (s u : ℝ) : Prop := (0 < s → u = 0) ∧ (s < 0 → u = 1)

def TargetAffine : Prop :=
  ∀ d : Data, 0 < d.cap → ∀ u v w z t : ℝ,
    H d u v = H d 0 0 + su d*u + sv d*v ∧
    H d (t*u+(1-t)*w) (t*v+(1-t)*z) = t*H d u v+(1-t)*H d w z

def TargetMinimum : Prop :=
  ∀ d : Data, 0 < d.cap → ∀ u v : ℝ, u ∈ Set.Icc (0:ℝ) 1 → v ∈ Set.Icc (0:ℝ) 1 →
    ((∀ w ∈ Set.Icc (0:ℝ) 1, ∀ z ∈ Set.Icc (0:ℝ) 1, H d u v ≤ H d w z) ↔
      selects (su d) u ∧ selects (sv d) v)

def sample : Data := ⟨1,1,1,1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,-1,1⟩

theorem nonvacuous : 0 < sample.cap ∧ su sample = 0 ∧ sv sample = 0 ∧
    H sample 0 0 = H sample 1 1 := by norm_num [H,sample,su,sv]

end

end BioProblems.Statements.CombinationControlAffine
