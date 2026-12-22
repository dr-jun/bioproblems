import BioProblems.Statements.EngagerLattice
open BioProblems.Statements.EngagerLattice

namespace BioProblems.Proofs.EngagerLattice

/- PMC7293198, 12248_2020_450_MOESM1_ESM.docx, supplementary equations (1)–(12) · https://pmc.ncbi.nlm.nih.gov/articles/PMC7293198/ -/
theorem solution_bivalent (a b c f : ℝ) (hb : 0<b) :
    2*a*f=b*(2*a*f/b) ∧ c*(2*a*f/b)=2*b*(a*c*f/b^2) := by
  constructor <;> field_simp

theorem solution_cycle (a b c d e : ℝ) :
    (2*a)*d*b*e = d*(2*a)*e*b ∧ c*d*(2*b)*e = d*c*e*(2*b) := by
  constructor <;> ring

theorem solution_dissipation (u v κ : ℝ) (hk : 0 < κ) :
    u*(κ*(v-u))+v*(κ*(u-v))= -κ*(u-v)^2 ∧
    (u*(κ*(v-u))+v*(κ*(u-v))=0 ↔ u=v) := by
  have h : u*(κ*(v-u))+v*(κ*(u-v))= -κ*(u-v)^2 := by ring
  exact ⟨h,by rw [h]; simp [hk.ne',sub_eq_zero]⟩

theorem solution_increase (a b x y : ℝ) (ha : 0≤a) (hb : 0<b)
    (hx : 0≤x) (hy : x<y) : boundShare a b x < boundShare a b y := by
  have hy' : 0<y := lt_of_le_of_lt hx hy
  unfold boundShare
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < b*(y-x)*(y+x+a*x*y) := by
    have : 0<y-x := sub_pos.mpr hy
    positivity
  nlinarith only [h]

theorem solution_ternary_ratio (u d g e : ℝ) :
    u*d/e*g = u*g/e*d := by ring

end BioProblems.Proofs.EngagerLattice
