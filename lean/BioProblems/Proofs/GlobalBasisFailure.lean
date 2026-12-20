import BioProblems.Statements.GlobalBasisFailure
open BioProblems.Statements.GlobalBasisFailure

/- RBF-Galerkin method, Eqs. (1)–(18), flexibility claim after (18), MRHC (19)–(20).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6287741.1/PMC6287741.1.xml -/
namespace BioProblems.Proofs.GlobalBasisFailure
noncomputable section

-- The constant radial function is a global radial function in (6).
theorem solution_kernel {I : Type} [Fintype I] (w : I → ℝ) (x y : ℝ) (t : I → ℝ) :
    (∑ i, w i * (fun _ : ℝ => (1:ℝ)) |x-t i|) =
      ∑ i, w i * (fun _ : ℝ => (1:ℝ)) |y-t i| := by rfl

theorem solution_rank : (1:ℝ)*1-1*1=0 ∧ (1:ℝ)*1-1/2*(1/2)≠0 := by norm_num

theorem solution_only_zero (k τ w u : ℝ) (hk : 0 < k) (ht : 0 < τ) (hw : 0 < w)
    (res : w * (k/τ^2*u) = 0) : u=0 := by
  exact (mul_eq_zero.mp ((mul_eq_zero.mp res).resolve_left hw.ne')).resolve_left
    (by positivity)

theorem solution_feasible_better (t : ℝ) (ht : 0 ≤ t) :
    let q := Real.exp (-t)
    let x := (1-(1+t)*q)/100
    let v := t*q/100
    (0 ≤ v ∧ v ≤ 1/20) ∧ 0 ≤ x ∧ x ≤ 1/100 ∧
      price x (1/100) ≤ price 0 0 - 1/100 := by
  have h : (1+t)*Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  have q := Real.exp_pos (-t)
  dsimp
  unfold price
  have := mul_nonneg ht q.le
  constructor
  · exact ⟨by positivity,by linarith⟩
  have hx : 0 ≤ (1-(1+t)*Real.exp (-t))/100 := by linarith
  have hu : (1-(1+t)*Real.exp (-t))/100 ≤ 1/100 := by linarith
  exact ⟨hx,hu,by nlinarith [mul_nonneg hx (sub_nonneg.mpr hu)]⟩

-- Raw input units, gain 1 per thousand, time constant 60 days.
theorem solution_raw_units (s : ℝ) (hs : 0 ≤ s) :
    let v := s*Real.exp (-s)/100
    let x := (1-(1+s)*Real.exp (-s))/100
    (0 ≤ v/60 ∧ v/60 ≤ 1/20) ∧
      (x-1)^2+((10:ℝ)-1000)^2 < (0-1)^2+((0:ℝ)-1000)^2 ∧
      (-2*v-x+1/100)/60^2 = -2/60*(v/60)-x/60^2+(1/1000)/60^2*10 := by
  obtain ⟨⟨ha,hb⟩,_,_,hc⟩ := solution_feasible_better s hs
  unfold price at hc
  dsimp
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by ring⟩

-- If the weighted Gram matrix is injective, a zero weak residual in
-- the trial space is identically zero in that space.
theorem solution_injective {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (hi : Function.Injective A) (v : E) (h : A v = 0) : v=0 :=
  hi (h.trans (map_zero A).symm)

end
end BioProblems.Proofs.GlobalBasisFailure
