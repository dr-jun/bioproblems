import BioProblems.Statements.LungLandmarkMoments

noncomputable section
namespace BioProblems.Proofs.LungLandmarkMoments
open BioProblems.Statements.LungLandmarkMoments

theorem solution_moment {ι : Type} [Fintype ι] (a b c d : ι → ℝ)
    (h : ∀ i, a i^2+b i^2+c i^2=d i^2) :
    (∑ i, a i^2)+(∑ i, b i^2)+(∑ i, c i^2)=∑ i, d i^2 := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

theorem solution_variance {ι : Type} [Fintype ι] (x : ι → ℝ) (m : ℝ)
    (h : ∑ i, x i=Fintype.card ι*m) :
    ∑ i, (x i-m)^2=(∑ i, x i^2)-Fintype.card ι*m^2 := by
  simp_rw [show ∀ i, (x i-m)^2=x i^2-2*m*x i+m^2 from fun i => by ring]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,h]
  simp
  ring

theorem solution_upper (a b c d x y z w : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hw : 0≤w) (h : a≤x) (g : b≤y) (j : c≤z) (k : w≤d) :
    momentGap a b c d ≤ momentGap x y z w := by
  unfold momentGap
  linarith [pow_le_pow_left₀ ha h 2,pow_le_pow_left₀ hb g 2,
    pow_le_pow_left₀ hc j 2,pow_le_pow_left₀ hw k 2]

theorem solution_rounding :
    momentGap 189 269 369 563 + momentGap 157 229 331 345 = -5100 ∧
    momentGap 183 271 377 565 + momentGap 149 227 329 343 = -5844 ∧
    momentGap 189 273 371 565 + momentGap 155 231 339 361 = -9348 := by norm_num [momentGap]

theorem solution_impossible (m d x y q : ℝ) (hq : 0≤q) (ht : q≤1)
    (hm : m≤x) (hd : d≤y) (hy : 0≤y) (h : x+y<0) : m+q*d≠0 := by
  linarith [mul_le_mul_of_nonneg_left hd hq,mul_le_mul_of_nonneg_right ht hy]

theorem solution_repair (m s r q : ℝ) (hq : 0<q) :
    m+q*(s-r^2)=0 ↔ r^2=s+m/q := by
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_threshold : (1895:ℕ)<2500 ∧ (2500:ℕ)<2805 ∧ (34:ℝ)/950<6/100 := by
  norm_num

end BioProblems.Proofs.LungLandmarkMoments
