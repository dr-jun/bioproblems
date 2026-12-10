import Mathlib

/-!
# BioProblems Statement: 4-State DNA Phylogenetic Secant Locus Scaling Homogeneity
Problem ID: `salmon-conjecture-4state-phylogenetics`
Source: Allman & Rhodes; Friedland (2013); MathOverflow 350311
License: MIT
-/

namespace BioProblems.Statements.SalmonScalingHomogeneity

/-- A 4×4×4 tensor representing joint probabilities on a 3-leaf, 4-state DNA tripod tree. -/
abbrev TripodTensor := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- Membership in the rank-≤ 4 phylogenetic secant locus (4 hidden ancestral nucleotide states). -/
def IsRankLeFour (T : TripodTensor) : Prop :=
  ∃ u v w : Fin 4 → Fin 4 → ℝ,
    ∀ i j k : Fin 4, T i j k = ∑ r : Fin 4, u r i * v r j * w r k

/-- Positive diagonal nucleotide-frequency rescaling on the three leaves. -/
def diagScale (a b c : Fin 4 → ℝ) (T : TripodTensor) : TripodTensor :=
  fun i j k => a i * b j * c k * T i j k

/-- Non-vacuity witness: the uniform 4-state nucleotide product tensor lies in the
rank-≤ 4 phylogenetic locus and has strictly positive entries. -/
theorem nonvacuous :
    ∃ T : TripodTensor, IsRankLeFour T ∧ ∀ i j k : Fin 4, 0 < T i j k := by
  let T : TripodTensor := fun _ _ _ => (1 : ℝ) / 64
  refine ⟨T, ?_, ?_⟩
  · refine ⟨fun r _ => if r.val = 0 then (1 : ℝ) / 4 else 0,
            fun r _ => if r.val = 0 then (1 : ℝ) / 4 else 0,
            fun r _ => if r.val = 0 then (1 : ℝ) / 4 else 0, ?_⟩
    intro i j k
    simp [T]
    norm_num
  · intro i j k
    dsimp [T]
    norm_num

/-- Target H1: The 4-state phylogenetic rank-≤ 4 locus is closed under arbitrary scalar
dilation (cone homogeneity) and arbitrary leaf-wise diagonal rescaling (`GL₄³` torus
invariance), and contains every rank-1 independent nucleotide distribution. -/
def TargetH1 : Prop :=
  (∀ (T : TripodTensor) (lam : ℝ),
    IsRankLeFour T → IsRankLeFour (fun i j k => lam * T i j k)) ∧
  (∀ (T : TripodTensor) (a b c : Fin 4 → ℝ),
    IsRankLeFour T → IsRankLeFour (diagScale a b c T)) ∧
  (∀ (p q s : Fin 4 → ℝ),
    IsRankLeFour (fun i j k => p i * q j * s k))

end BioProblems.Statements.SalmonScalingHomogeneity
