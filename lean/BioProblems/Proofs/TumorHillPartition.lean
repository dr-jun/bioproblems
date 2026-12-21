import BioProblems.Statements.TumorHillPartition
open BioProblems.Statements.TumorHillPartition

namespace BioProblems.Proofs.TumorHillPartition

/- PMC9729937 · Mathematical model of chemosensitive and chemoresistant populations, Fig. 4A–D · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729937/ -/
theorem solution_gain_pos {z : ℝ} (hz : 0 ≤ z) (n : ℕ) : 0 < gain z n := by
  unfold gain
  positivity

theorem solution_arbitrary_split {z s r : ℝ} (hz : 0 ≤ z) (hs : 0 < s) (m n : ℕ) :
    total s r z n ≤ total s r z m ↔ gain z m ≤ gain z n := by
  unfold total
  rw [add_le_add_iff_right, div_le_div_iff₀ (solution_gain_pos hz n) (solution_gain_pos hz m),
    mul_le_mul_iff_right₀ hs]

theorem solution_opposing {r a b : ℝ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    r/a < r/b ↔ b < a := by
  rw [div_lt_div_iff₀ ha hb, mul_lt_mul_iff_right₀ hr]

theorem solution_two (z : ℝ) (hz : 0 < z) :
    gain z 1 < gain z 2 ↔ 8 < z := by
  norm_num [gain]
  constructor <;> intro h
  · by_contra! he
    nlinarith [mul_nonneg hz.le (sub_nonneg.mpr he)]
  · nlinarith [mul_pos hz (sub_pos.mpr h)]

theorem solution_envelope_derivative {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => Real.log (1+x)-2*x/(1+x)) ((t-1)/(1+t)^2) t := by
  have h := (hasDerivAt_id' t).const_add 1
  have hp : (1:ℝ)+t ≠ 0 := by positivity
  have hd := (h.log hp).sub (((hasDerivAt_id' t).const_mul 2).div h hp)
  convert hd using 1 <;> first | rfl | (field_simp; ring)

theorem solution_tie {r z : ℝ} (m n : ℕ) : total 0 r z m = total 0 r z n := by
  simp [total]

theorem solution_unit_check :
    gain ((1/100/(16/5))^2) 2 < gain ((1/100/(16/5))^2) 1 ∧
    gain ((10/(16/5))^2) 1 < gain ((10/(16/5))^2) 2 := by
  norm_num [gain]

end BioProblems.Proofs.TumorHillPartition
