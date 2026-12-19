import BioProblems.Statements.DietResistanceCostate

open BioProblems.Statements.DietResistanceCostate

/- Model3, ocp, thm6, thm7 (adjoint1–2, optimalitycond), Simulation results
   https://arxiv.org/src/2301.10553 -/
namespace BioProblems.Proofs.DietResistanceCostate
noncomputable section

theorem solution_first_variation (k m S R η d p ε : ℝ) :
    -p*((k*R*(1-m*(S+ε+η*R))+d*(S+ε))-
      (k*R*(1-m*(S+η*R))+d*S)) = ε*transferTerm m k R d p := by
  unfold transferTerm
  ring

theorem solution_sign (k m R d p : ℝ) (hd : 0 < d) (hp : 0 < p) :
    transferTerm m k R d p < printedTerm m k R d p := by
  unfold transferTerm printedTerm
  nlinarith [mul_pos hd hp]

theorem solution_balance (S R a b k m d : ℝ) :
    (a*S*(1-m*(S+R))-b*S-d*S)+(k*R*(1-m*(S+R))+d*S) =
    (a*S+k*R)*(1-m*(S+R))-b*S := by ring

theorem solution_terminal_gap (A D w : ℝ) (ha : 0 < A) (hd : 0 < D) (hw : 0 < w) :
    0 < A*D*w/3 := by positivity

theorem solution_clipped (w b u x : ℝ) (hw : 0 < w)
    (h : 0 ≤ (w*u-b)*(x-u)) :
    w/2*u^2-b*u ≤ w/2*x^2-b*x := by
  nlinarith [mul_nonneg hw.le (sq_nonneg (x-u))]

theorem solution_survival (s a : ℝ) (hs : 0 < s) : 0 < s * Real.exp a :=
  mul_pos hs (Real.exp_pos a)

theorem solution_detection (t : ℝ) (h : 0 ≤ t) :
    ((t+499 < 1/(4*(1/2000:ℝ))) ↔ t < 1) ∧
    ((1/(4*(1/2000:ℝ)) ≤ t+499) ↔ 1 ≤ t) ∧
    499 ≤ t+499 := by
  have hh : 1/(4*(1/2000:ℝ)) = 500 := by norm_num
  rw [hh]
  refine ⟨⟨fun _h => ?_,fun _h => ?_⟩,⟨fun _h => ?_,fun _h => ?_⟩,?_⟩ <;> linarith

theorem solution_weight_sign (A D w : ℝ) (ha : 0<A) (hd : 0<D) (hw : 0<w) :
    0 < A*D*w/3 ∧ 0 < A*w+D*(w-w) := by
  rw [sub_self, mul_zero, add_zero]
  constructor <;> positivity

end
end BioProblems.Proofs.DietResistanceCostate
