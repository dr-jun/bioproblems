import BioProblems.Statements.MaturationLawFibres

/- 10.1080/15326340802232244 • Theorem labelled th:law, eq:moy, subsection ss:identif
   Injectivity of full conditional count law at deterministic initial count, time-varying intensities, possible zero rates, delay and compensating transformations including unit input. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.MaturationLawFibres
open BioProblems.Statements.MaturationLawFibres
noncomputable section

theorem solution_obstruction {m p q b c : ℝ} (hm : 0 < m)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    moments m p b = moments m q c ↔ p = q ∧ b = c := by
  simp only [moments, Prod.mk.injEq]
  constructor
  · rintro ⟨he,hv⟩
    have hs : p^2 = q^2 := mul_left_cancel₀ hm.ne' (by linarith)
    have h : p = q := by nlinarith
    rw [h] at he
    exact ⟨h,by linarith⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem solution_empty (p q b c : ℝ) : moments 0 p b = moments 0 q c ↔ b = c := by
  simp [moments]

theorem solution_compensation (r g h : ℝ) :
    arrivals (arrivals r g) h = arrivals r (g+h) := by
  unfold arrivals
  rw [mul_assoc, ← Real.exp_add, neg_add]

theorem solution_fibre (r s g h : ℝ) :
    arrivals r g = arrivals s h ↔ s = r * Real.exp (h-g) := by
  unfold arrivals
  rw [eq_comm, ← eq_div_iff (Real.exp_pos (-h)).ne', mul_div_assoc,
      ← Real.exp_sub, show -g - -h = h-g by ring]

theorem solution_unit (r g : ℝ) :
    (∃ h : ℝ, 0 ≤ h ∧ arrivals 1 h = arrivals r g) ↔
    0 < arrivals r g ∧ arrivals r g ≤ 1 := by
  constructor
  · rintro ⟨h,hh,he⟩
    rw [← he]
    simp [arrivals,hh,Real.exp_pos]
  rintro ⟨ha,hb⟩
  refine ⟨-Real.log (arrivals r g),neg_nonneg.mpr (Real.log_nonpos ha.le hb),?_⟩
  simp only [arrivals,one_mul,neg_neg]
  exact Real.exp_log ha

theorem solution_unit_counterexamples :
    (¬ ∃ h : ℝ, 0 ≤ h ∧ arrivals 1 h = arrivals 2 0) ∧
    (¬ ∃ h : ℝ, 0 ≤ h ∧ arrivals 1 h = arrivals 0 0) := by
  rw [solution_unit,solution_unit]
  norm_num [arrivals]

theorem solution_shift {τ : ℝ} (ht : 0 < τ) (u w : ℝ) :
    u+w-(w/τ)/(1/τ) = u := by field_simp; ring

end
end BioProblems.Proofs.MaturationLawFibres
