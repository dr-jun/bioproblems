import BioProblems.Statements.SynergyBox

open BioProblems.Statements.SynergyBox

/- TrackBNine · General formulation, BasicEquation, costFunction, Optimality and OptimalClosedForm
   https://arxiv.org/src/2502.12079 -/
namespace BioProblems.Proofs.SynergyBox
noncomputable section

theorem solution_cross_gradient (a b c u v : ℝ) :
    HasDerivAt (fun s => a*s^2/2+b*v^2/2+c*v*s) (a*u+c*v) u := by
  have h := (((((hasDerivAt_id' u).pow 2).const_mul a).div_const (2:ℝ)).add_const
    (b*v^2/2)).add ((hasDerivAt_id' u).const_mul (c*v))
  rw [show a*u+c*v = a*((↑(2:ℕ):ℝ)*u^((2:ℕ)-1)*1)/2+c*v*1 by norm_num; ring]
  exact h

theorem solution_index : (2:ℕ) ∈ Finset.Icc 1 2 ∧ (2:ℕ) ∉ Finset.Icc 1 1 := by
  norm_num

theorem solution_state_weight (t : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    0 ≤ t ∧ (1:ℝ)*1^2/2 > t*1^2/2 := by
  exact ⟨ht,by linarith⟩

theorem solution_gap (u v : ℝ) :
    ham u v - ham (1/2) (1/2) =
    ((u-1/2)^2+(v-1/2)^2+(u-v)^2)/4 := by
  unfold ham action
  ring

theorem solution_triangular :
    (1/4:ℝ) + 0*(3/8) = 1/4 ∧ (3/8:ℝ) - (1/4)/2 = 1/4 ∧
    ham (1/2) (1/2) < ham (1/4) (3/8) := by norm_num [ham,action]

theorem solution_terminal_dual (s : ℝ) :
    3/8-s ≤ (Real.exp (2*(3/8-s))-1)/2 := by
  linarith [Real.add_one_le_exp (2*(3/8-s))]

theorem solution_mixing (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ mixingGap u v ∧ (mixingGap u v = 0 ↔ (u=1 ∧ v=0) ∨ (u=0 ∧ v=1)) := by
  have eq : mixingGap u v = (u+v-1)^2/2 + u*v := by unfold mixingGap; ring
  rw [eq]
  have hp := mul_nonneg hu hv
  refine ⟨by positivity, ?_⟩
  constructor
  · intro he
    have h1 : u+v=1 := by nlinarith [sq_nonneg (u+v-1)]
    have h2 : u*v=0 := by nlinarith [sq_nonneg (u+v-1)]
    rcases mul_eq_zero.mp h2 with h|h
    · exact Or.inr ⟨h, by linarith⟩
    · exact Or.inl ⟨by linarith,h⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

theorem solution_no_diagonal (u v x : ℝ) (hx : 0 < x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : -u*x = -v*x) : 0 < mixingGap u v := by
  have h := solution_mixing u v hu hv
  refine lt_of_le_of_ne h.1 (fun eq => ?_)
  rcases h.2.mp eq.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> nlinarith

end
end BioProblems.Proofs.SynergyBox
