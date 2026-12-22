import BioProblems.Statements.FrontPersistence

namespace BioProblems.Proofs.FrontPersistence
open BioProblems.Statements.FrontPersistence

theorem solution_difference (a r t : ℝ) (i : ℕ) :
    msdDiff (msdLag a r t) i = a*r^i*(1-r)^2 := by
  simp only [msdDiff,msdLag,pow_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem solution_ratio (a r t : ℝ) (ha : 0 < a) (hr : r < 1) :
    msdDiff (msdLag a r t) 1 / msdDiff (msdLag a r t) 0 = r := by
  rw [solution_difference,solution_difference,pow_zero,pow_one]
  have := sub_pos.mpr hr
  field_simp

theorem solution_identify (a b r s u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hr : r < 1) (hs : s < 1)
    (h : ∀ i ≤ 3, msdLag a r u i = msdLag b s v i) : r=s ∧ a=b := by
  have h0 : msdDiff (msdLag a r u) 0 = msdDiff (msdLag b s v) 0 := by
    unfold msdDiff
    rw [h 2 (by decide),h 1 (by decide),h 0 (by decide)]
  have h1 : msdDiff (msdLag a r u) 1 = msdDiff (msdLag b s v) 1 := by
    unfold msdDiff
    rw [h 3 (by decide),h 2 (by decide),h 1 (by decide)]
  have he : r=s := by
    calc
      r = _ := (solution_ratio a r u ha hr).symm
      _ = s := by rw [h0,h1,solution_ratio b s v hb hs]
  subst s
  rw [solution_difference,solution_difference,pow_zero,mul_one,mul_one] at h0
  exact ⟨rfl,mul_right_cancel₀ (pow_ne_zero 2 (sub_pos.mpr hr).ne') h0⟩

theorem solution_log (h P : ℝ) (hh : 0 < h) (hp : 0 < P) :
    -h / Real.log (Real.exp (-h/P)) = P := by
  rw [Real.log_exp]
  field_simp

theorem solution_no_motion (r s u v : ℝ) : msdLag 0 r u = msdLag 0 s v := by
  funext i
  simp [msdLag]

end BioProblems.Proofs.FrontPersistence
