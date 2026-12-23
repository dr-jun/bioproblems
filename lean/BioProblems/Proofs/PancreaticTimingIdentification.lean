import BioProblems.Statements.PancreaticTimingIdentification
open BioProblems.Statements.PancreaticTimingIdentification

namespace BioProblems.Proofs.PancreaticTimingIdentification

/- PMC5265784 · Methods on RDI and OS, Results Figure 2 and timing strata · https://pmc.ncbi.nlm.nih.gov/articles/PMC5265784/ -/
theorem solution_bounds (s r z : ℝ) :
    (∃ u v : ℝ, 0 ≤ u ∧ u ≤ 44 ∧ 0 ≤ v ∧ v ≤ 90 ∧ effect s r u v = z) ↔
    (s-r-90)/134 ≤ z ∧ z ≤ (s+44-r)/134 := by
  unfold effect
  constructor
  · rintro ⟨u,v,ha,hb,hc,hd,rfl⟩
    constructor <;> linarith
  · rintro ⟨hl,hr⟩
    let t := z-(s-r-90)/134
    refine ⟨44*t,90*(1-t),?_⟩
    unfold t
    constructor
    · linarith
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

theorem solution_sign (s r : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 90) (hr : 0 ≤ r) (hr' : r ≤ 44) :
    effect s r 0 90 ≤ 0 ∧ 0 ≤ effect s r 44 0 ∧
    effect s r 44 0 - effect s r 0 90 = 1 := by
  unfold effect
  refine ⟨by linarith,by linarith,by ring⟩

theorem solution_rdi (a p : ℝ) (hp : 0 < p) :
    (4/5 ≤ a/p ↔ 4*p ≤ 5*a) ∧ (a/p < 4/5 ↔ 5*a < 4*p) := by
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_contrast (w : ℝ) :
    (0 < w*(45.8-43.8)+(1-w)*(25.8-29.7) ↔ 39/59 < w) ∧
    (w*(45.8-43.8)+(1-w)*(25.8-29.7) = 0 ↔ w = 39/59) := by
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_groups : (53:ℝ)/90-26/44 = -1/495 ∧
    (53:ℝ)*18/(26*37)=477/481 := by norm_num

end BioProblems.Proofs.PancreaticTimingIdentification
