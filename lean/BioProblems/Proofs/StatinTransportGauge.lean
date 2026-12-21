import BioProblems.Statements.StatinTransportGauge
open BioProblems.Statements.StatinTransportGauge

namespace BioProblems.Proofs.StatinTransportGauge

/- PMC3117731, Eqs 1–13, Fig 3, additional file 7 · https://doi.org/10.1186/1752-0509-5-66 -/
theorem solution_gauge (i e p h x y : ℝ) :
    net (i-h) (e-h) (p+h) x y=net i e p x y := by unfold net;ring
theorem solution_fiber (i e p u v w : ℝ) :
    (∀ x y, net i e p x y=net u v w x y) ↔
      ∃ h : ℝ, u=i-h ∧ v=e-h ∧ w=p+h := by
  constructor
  · intro f
    have h := f 1 0
    have k := f 0 1
    unfold net at h k
    exact ⟨w-p,by linarith,by linarith,by ring⟩
  · rintro ⟨h,rfl,rfl,rfl⟩ x y
    exact (solution_gauge i e p h x y).symm
theorem solution_admissible (i e p h : ℝ) :
    (0 ≤ i-h ∧ 0 ≤ e-h ∧ 0 ≤ p+h) ↔ -p ≤ h ∧ h  ≤  min i e := by
  rw [le_min_iff]
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.StatinTransportGauge
