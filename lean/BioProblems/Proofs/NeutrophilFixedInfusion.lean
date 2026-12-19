import BioProblems.Statements.NeutrophilFixedInfusion

open BioProblems.Statements.NeutrophilFixedInfusion

/- Equations (2.2)–(2.9), treatments I–IV and timing windows
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8808100.1/PMC8808100.1.xml -/
namespace BioProblems.Proofs.NeutrophilFixedInfusion
noncomputable section

theorem solution_control (a b u v : ℝ) (_hb : 0<b)
    (h : 0 ≤ (a+b*u)*(v-u)) :
    charge a b u + b*(v-u)^2/2 ≤ charge a b v := by
  unfold charge
  linarith

theorem solution_unique (a b u v : ℝ) (hb : 0<b)
    (hu : 0 ≤ (a+b*u)*(v-u)) (hv : 0 ≤ (a+b*v)*(u-v)) : u=v := by
  by_contra h
  nlinarith [mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

theorem solution_budget (M H A : ℝ) (hH : 0<H) :
    (∃ u : ℝ, 0 ≤ u ∧ u ≤ M ∧ H*u=A) ↔ 0 ≤ A ∧ A ≤ M*H := by
  constructor
  · rintro ⟨u,h,k,rfl⟩
    exact ⟨mul_nonneg hH.le h,by nlinarith⟩
  · rintro ⟨h,k⟩
    exact ⟨A/H,by positivity,(div_le_iff₀ hH).mpr k,by field_simp⟩

theorem solution_enclosure (V grid B L H h : ℝ)
    (lo : V ≤ grid) (hi : grid ≤ V + gap B L H h) :
    0 ≤ grid-V ∧ grid-V ≤ gap B L H h := by constructor <;> linarith

theorem solution_exact (J V : ℝ) (h : V ≤ J)
    (k : ∀ ε : ℝ, 0<ε → J ≤ V+ε) : J=V := by
  by_contra hne
  have hp : 0<(J-V)/2 := by linarith [lt_of_le_of_ne h (Ne.symm hne)]
  linarith [k _ hp]

end
end BioProblems.Proofs.NeutrophilFixedInfusion
