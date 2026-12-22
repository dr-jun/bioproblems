import BioProblems.Statements.MembraneFcsComponents

noncomputable section
namespace BioProblems.Proofs.MembraneFcsComponents
open BioProblems.Statements.MembraneFcsComponents

theorem solution_membrane (g b : ℝ) (hg : 0 < g) (hb : 0 < b) :
    (tailData g b).2 / (tailData g b).1 = b ∧
    (tailData g b).1 ^ 2 / (tailData g b).2 = g := by
  simp only [tailData]
  constructor
  · field_simp
  · field_simp

theorem solution_injective (g b h c : ℝ) (hg : 0 < g) (hb : 0 < b)
    (hh : 0 < h) (hc : 0 < c) (e : tailData g b = tailData h c) :
    b=c ∧ g=h := by
  have m := solution_membrane g b hg hb
  rw [e] at m
  have n := solution_membrane h c hh hc
  exact ⟨m.1.symm.trans n.1,m.2.symm.trans n.2⟩

theorem solution_absent (b c : ℝ) : tailData 0 b = tailData 0 c := by simp [tailData]

theorem solution_free (a S f h : ℝ) (ha : 0 < a) (hs : 0 < S) :
    f*S*a*Real.sqrt a = h*S*a*Real.sqrt a ↔ f = h := by
  rw [mul_left_inj' (Real.sqrt_pos.mpr ha).ne',mul_left_inj' ha.ne',mul_left_inj' hs.ne']

theorem solution_triplet (T U : ℝ) (ht : T < 1) (hu : U < 1) :
    gain T = gain U ↔ T = U := by
  rw [gain,gain,div_eq_div_iff (sub_pos.mpr ht).ne' (sub_pos.mpr hu).ne']
  constructor <;> intro e <;> nlinarith

theorem solution_lifetime (t z d x : ℝ) (ht : 0 < t) (hz : 0 < z) (hd : 0 < d)
    (hx : 0 < x) : x * Real.exp (-d/t) = x * Real.exp (-d/z) ↔ t = z := by
  rw [mul_right_inj' hx.ne',Real.exp_eq_exp,div_eq_div_iff ht.ne' hz.ne']
  constructor
  · intro e
    exact (mul_left_cancel₀ (neg_ne_zero.mpr hd.ne') e).symm
  · rintro rfl
    rfl

theorem solution_calibrated (u v t : ℝ) (h : 0 < u) (hu : u < v) (ht : 0 < t) :
    325*t/v < 325*t/u := div_lt_div_of_pos_left (by positivity) h hu

theorem solution_bands :
    (0.31:ℝ)+0.01 < 0.44-0.01 ∧ (0.44:ℝ)+0.01 < 0.53-0.02 ∧
    (0:ℝ)/(1-0)*Real.exp (-1/2)=(0:ℝ)/(1-0)*Real.exp (-1/4) := by norm_num

end BioProblems.Proofs.MembraneFcsComponents
