import BioProblems.Statements.CryptRenewalFold

open BioProblems.Statements.CryptRenewalFold

namespace BioProblems.Proofs.CryptRenewalFold

noncomputable section

open Real

theorem solution_derivative (k y d : ℝ) (β : ℝ → ℝ) (hd : HasDerivAt β d y) :
    HasDerivAt (supply k β) (1-k*(β y+y*d)) y := by
  convert! (hasDerivAt_id' y).mul ((hd.const_mul k).const_sub 1) using 1
  ring

theorem solution_fold_witness :
    HasDerivAt (supply 2 (fun y => 1/4+y/8)) 0 1 ∧
    (2:ℝ)*(3/8+1/8) ≠ 0 ∧ (0:ℝ) < 1 ∧ (1/4:ℝ) ≠ 5/8 := by
  refine ⟨?_,by norm_num,by norm_num,by norm_num⟩
  convert! solution_derivative 2 1 (1/8) (fun y => 1/4+y/8) (((hasDerivAt_id' 1).div_const 8).const_add (1/4)) using 1
  norm_num

theorem solution_fold : TargetFold := by
  intro u y hu hy
  unfold step
  rcases le_total (1/2+y/4) (5/4) with h | h
  · rw [min_eq_left h]
    constructor
    · intro e
      refine ⟨?_,?_,?_⟩
      · by_contra! hn
        have := le_antisymm hn hy
        subst y
        linarith
      · by_contra! hn
        nlinarith
      · linarith
    · rintro ⟨_,_,e⟩
      linarith
  · rw [min_eq_right h]
    constructor
    · intro e
      linarith
    · rintro ⟨_,h',_⟩
      linarith

theorem solution_count : TargetCount := by
  intro u hu
  refine ⟨?_,?_,?_⟩
  · intro h
    let r := √(1-4*u)
    have hr : 0 < r := sqrt_pos.mpr (by linarith)
    have hr1 : r < 1 := (sqrt_lt (by linarith) (by norm_num)).mpr (by linarith)
    have hr2 : r^2 = 1-4*u := sq_sqrt (by linarith)
    refine ⟨1-r,1+r,by linarith,by linarith,by linarith,by linarith,?_⟩
    intro y hy
    rw [solution_fold u y hu hy]
    constructor
    · rintro ⟨_,_,e⟩
      have f : (y-(1-r))*(y-(1+r)) = 0 := by linarith
      simpa [sub_eq_zero] using (mul_eq_zero.mp f)
    · rintro (rfl | rfl) <;> refine ⟨by linarith, by linarith, by linarith⟩
  · intro h y hy
    rw [solution_fold u y hu hy,h]
    constructor
    · rintro ⟨_,_,e⟩
      nlinarith
    · rintro rfl
      norm_num
  · intro h y hy
    unfold step
    rcases le_total (1/2+y/4) (5/4) with g | g
    · rw [min_eq_left g]
      nlinarith [sq_nonneg (y-1)]
    · rw [min_eq_right g]
      linarith

/-- If the low and high clauses are both imposed below y₁,
a function satisfying the printed clauses cannot have distinct plateaux. -/
theorem solution_piece (β : ℝ → ℝ) (l h y₁ : ℝ) (hl : l < h)
    (hmin : ∀ y < y₁, β y = l) (hmax : ∀ y < y₁, β y = h) : False := by
  have k : y₁-1 < y₁ := by linarith
  exact hl.ne ((hmin _ k).symm.trans (hmax _ k))

end

end BioProblems.Proofs.CryptRenewalFold
