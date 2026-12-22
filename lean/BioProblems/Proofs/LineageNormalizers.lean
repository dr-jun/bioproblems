import BioProblems.Statements.LineageNormalizers

namespace BioProblems.Proofs.LineageNormalizers
open BioProblems.Statements.LineageNormalizers

theorem solution_affine (a b U V e : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hu : 0 < U)
    (hv : 0 < V) (he : 0 < e) : a/fractionScore a b U V e = U/V*b+e*U := by
  have hd : 0 < b/V+e := by positivity
  unfold fractionScore
  field_simp

theorem solution_reconstruct (u v x y p q e : ℝ)
    (h : u=p*x+e*q) (k : v=p*y+e*q) (hne : x ≠ y) (he : 0 < e) :
    p = (u-v)/(x-y) ∧ q = (x*v-y*u)/(e*(x-y)) := by
  have hl : x-y ≠ 0 := sub_ne_zero.mpr hne
  subst u v
  constructor <;> field_simp <;> ring

theorem solution_count_failure :
    (12:ℝ)/(5+1/10000) < 3 ∧
    11.82285 < fractionScore 12 5 518 2689 (1/10000) ∧
    fractionScore 12 5 518 2689 (1/10000) < 11.82286 := by
  norm_num [fractionScore]

theorem solution_unique_normalizer (a b U V K e : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hu : 0 < U) (hv : U < V) (hk : V < K) (he : 0 < e) :
    fractionScore a b V (K-V) e < fractionScore a b U (K-U) e := by
  have ht := hu.trans hv
  have h1 := sub_pos.mpr hk
  have h2 := sub_pos.mpr (hv.trans hk)
  have f := div_lt_div_of_pos_left ha hu hv
  have g := div_le_div_of_nonneg_left hb h1 (show K-V ≤ K-U by linarith)
  unfold fractionScore
  exact (div_lt_div_of_pos_right f (show 0 < b/(K-V)+e by positivity)).trans_le
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_left g e))

theorem solution_shrink (x e : ℝ) (hx : 0 < x) (he : 0 < e) :
    x/(x+e) < 1 := (div_lt_iff₀ (by positivity : 0 < x+e)).mpr (by linarith)

theorem solution_resampling_bias (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    1/((x+y)/2) < (1/x+1/y)/2 := by
  field_simp
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]

end BioProblems.Proofs.LineageNormalizers
