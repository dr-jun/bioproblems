import BioProblems.Statements.PrognosisOccupancy
open BioProblems.Statements.PrognosisOccupancy

/- PBN intervention, Eqs. (3)–(16), Theorem 1 and tie rule.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5270461.1/PMC5270461.1.xml -/
namespace BioProblems.Proofs.PrognosisOccupancy
noncomputable section

theorem solution_recovery {X A : Type} [Fintype X] [Fintype A]
    (v : X → A → ℝ) (P : X → A → X → ℝ)
    (pos : ∀ x, 0 < Mass (v x))
    (balance : ∀ y, Mass (v y) = ∑ x, ∑ a, v x a * P x a y) :
    (∀ x, ∑ a, v x a / Mass (v x) = 1) ∧
    ∀ y, Mass (v y) = ∑ x, Mass (v x) * (∑ a, v x a / Mass (v x)*P x a y) := by
  constructor
  · intro x
    rw [← Finset.sum_div]
    exact div_self (pos x).ne'
  · intro y
    conv_lhs => rw [balance y]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have h := (pos x).ne'
    field_simp

theorem solution_bayes {X I : Type} [Fintype X] [Fintype I]
    (w : X → I → ℝ) (best g : X → I) (h : ∀ x i, w x i ≤ w x (best x)) :
    (∑ x, (Mass (w x)-w x (best x))) ≤ ∑ x, (Mass (w x)-w x (g x)) := by
  exact Finset.sum_le_sum fun x _ => sub_le_sub_left (h x (g x)) _

theorem solution_posterior {I : Type} [Fintype I] (v : I → ℝ) (h : 0 < Mass v) :
    ∑ i, v i/Mass v = 1 := by
  rw [← Finset.sum_div]
  exact div_self h.ne'

theorem solution_tied_policy :
    (0:ℝ)<1/2 ∧ (1:ℝ)/2<1 ∧ ∀ a : ℝ, a*(1/2)+(1-a)*(1/2)=1/2 := by
  refine ⟨by norm_num,by norm_num,fun a => ?_⟩
  ring

-- The minimal support LP solution can be taken deterministic.
-- A kernel direction supported on positive entries stays feasible up
-- to the minimum ratio. The proof below checks the boundary step.
theorem solution_pivot {I : Type} (v d : I → ℝ) (t : ℝ) (j : I)
    (hv : ∀ i, 0 ≤ v i) (ht : 0 < t) (hj : 0 < d j) (hit : t = v j / d j)
    (lo : ∀ i, 0 < d i → t ≤ v i / d i) :
    (∀ i, 0 ≤ v i-t*d i) ∧ v j-t*d j=0 := by
  refine ⟨fun i => ?_,sub_eq_zero.mpr ((eq_div_iff hj.ne').mp hit).symm⟩
  rcases le_or_gt (d i) 0 with h|h
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos ht.le h).trans (hv i))
  · exact sub_nonneg.mpr ((le_div_iff₀ h).mp (lo i h))

end
end BioProblems.Proofs.PrognosisOccupancy
