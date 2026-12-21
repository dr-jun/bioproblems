import BioProblems.Statements.WntPatternBand
open BioProblems.Statements.WntPatternBand

namespace BioProblems.Proofs.WntPatternBand

/- PMC5327728, Fig 2A–D and reaction diffusion model · https://doi.org/10.15252/msb.20167386 -/
theorem solution_band (D H k s : ℝ) (hk : 0<k) :
    dispersion D H k s < 0 ↔ (2*k*s-H)^2 < H^2-4*k*D := by
  rw [← mul_lt_mul_iff_right₀ (show 0<4*k by positivity)]
  unfold dispersion
  constructor <;> intro h <;> linarith
theorem solution_threshold (D H k : ℝ) (hD : 0<D) (hk : 0<k) :
    (∃ s : ℝ, 0<s ∧ dispersion D H k s < 0) ↔ 0<H ∧ 4*k*D < H^2 := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hb := (solution_band D H k s hk).mp h
    unfold dispersion at h
    constructor
    · by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn hs.le,mul_nonneg hk.le (sq_nonneg s)]
    · linarith [sq_nonneg (2*k*s-H)]
  · rintro ⟨hp,h⟩
    refine ⟨H/(2*k), by positivity,(solution_band D H k _ hk).mpr ?_⟩
    rw [mul_div_cancel₀ _ (by positivity : 2*k≠0),sub_self,zero_pow (by decide : 2≠0)]
    linarith
theorem solution_switch (x y u v : ℝ) : (x-u+v)+(y+u-v)=x+y := by ring

end BioProblems.Proofs.WntPatternBand
