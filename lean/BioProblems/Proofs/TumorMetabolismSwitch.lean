import BioProblems.Statements.TumorMetabolismSwitch
open BioProblems.Statements.TumorMetabolismSwitch

namespace BioProblems.Proofs.TumorMetabolismSwitch

/- PMC5380541 · Model equations (1)–(5), shifted Hill function and metabolic phenotypes · https://pmc.ncbi.nlm.nih.gov/articles/PMC5380541/ -/
theorem solution_ratio (u v t : ℝ) (ht : 0 ≤ t) : hs u t/hs v t=rho u v t := by
  unfold hs rho
  rw [div_div_div_cancel_right₀ (by positivity : 1+t≠0)]

theorem solution_steady (u v t g k x : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) (hk : 0 < k) :
    g * hs u t - x*k*hs v t=0 ↔ x=g/k*rho u v t := by
  unfold hs rho
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_comparison (u v t s : ℝ) (hv : 0 ≤ v) (hs : 0 ≤ s) (ht : s < t) :
    rho u v s < rho u v t ↔ v < u := by
  have h := hs.trans ht.le
  unfold rho
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro a
    by_contra! hu
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ht.le)]
  · intro a
    nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr ht)]

theorem solution_flat (v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) : rho v v t=1 :=
  div_self (by positivity : 1+v*t≠0)

theorem solution_inverse (u v t : ℝ) (hv : 0 ≤ v) (ht : 0 ≤ t) (h : u ≠ v) :
    (rho u v t-1)/(u-v*rho u v t)=t := by
  have hd : u-v*rho u v t ≠ 0 := by
    unfold rho
    field_simp
    intro a
    rw [div_eq_zero_iff] at a
    rcases a with h1|h2
    · apply h
      linarith
    · exact (by positivity : 0 < 1+v*t).ne' h2
  rw [div_eq_iff hd]
  unfold rho
  field_simp
  ring

end BioProblems.Proofs.TumorMetabolismSwitch
