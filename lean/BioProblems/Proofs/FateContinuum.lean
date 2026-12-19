import BioProblems.Statements.FateContinuum
open BioProblems.Statements.FateContinuum

/- Symmetric Eqs. (3.3)–(3.11), (3.14)–(3.15), Figures 2 and 4. PMC graphics e056–e065, e087, e089.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3098230.1/PMC3098230.1.xml -/
namespace BioProblems.Proofs.FateContinuum
noncomputable section

theorem solution_rest (a b c d f x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (hf : f ≠ 0) (hp : den b c d x y ≠ 0) (hq : den b c d y x ≠ 0) :
    rest a b c d f x y ↔ a = f*den b c d x y ∧ (b=c ∨ x=y) := by
  have one (u v : ℝ) (hu : u ≠ 0) (h : den b c d u v ≠ 0) :
      rate a b c d f u v = 0 ↔ a = f*den b c d u v := by
    rw [rate, sub_eq_zero, div_eq_iff h, mul_right_comm f u, mul_left_inj' hu]
  rw [rest, one x y hx hp, one y x hy hq]
  have e : den b c d x y - den b c d y x = (b-c)*(x-y) := by unfold den; ring
  constructor
  · rintro ⟨h,k⟩
    have g := mul_left_cancel₀ hf (h.symm.trans k)
    rw [g,sub_self] at e
    refine ⟨h, ?_⟩
    simpa only [sub_eq_zero] using mul_eq_zero.mp e.symm
  · rintro ⟨h,k⟩
    have g : den b c d x y = den b c d y x := by
      apply sub_eq_zero.mp
      rw [e]
      rcases k with rfl | rfl <;> ring
    exact ⟨h,by rwa [← g]⟩

theorem solution_origin (a b c d f : ℝ) (hd : 0 < d) :
    HasDerivAt (fun x => rate a b c d f x 0) ((a-d*f)/d) 0 := by
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul a).div
    (((hasDerivAt_id' (0:ℝ)).const_mul b).add_const d) (by simpa using hd.ne')).sub
      ((hasDerivAt_id' (0:ℝ)).const_mul f)
  have g : (fun x => rate a b c d f x 0) =
      (((fun y => a * y) / fun x : ℝ => b * x + d) - fun y => f * y) := by
    funext x
    simp [rate,den]
  rw [g]
  convert h using 1 <;> first | rfl | (simp only [mul_zero,zero_add,mul_one,zero_mul,sub_zero]; field_simp)

theorem solution_printed_origin : ((5-2*1)/2 : ℝ) ≠ (5-2*1)/1 := by norm_num

theorem solution_ratio (x y b c d a f : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : den b c d x y ≠ 0) (g : den b c d y x ≠ 0) :
    rate a b c d f x y / x - rate a b c d f y x / y =
      a*(c-b)*(x-y)/(den b c d x y * den b c d y x) := by
  unfold rate
  field_simp
  unfold den
  ring

theorem solution_modes (r b c s : ℝ) :
    (-r*(s+b)) + (-r*(s+c)) = -r*(2*s+b+c) ∧
    (-r*(s+b)) - (-r*(s+c)) = r*(c-b) := by constructor <;> ring

theorem solution_normal (x y b k : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (_hb : 0 ≤ b) (hk : 0 < k) (e : x*y+b*(x+y)=k) :
    -(x*(y+b)+y*(x+b)) < 0 := by nlinarith [mul_nonneg hx hy]

end
end BioProblems.Proofs.FateContinuum
