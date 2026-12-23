import BioProblems.Statements.AgeSedationCrossings
open BioProblems.Statements.AgeSedationCrossings

namespace BioProblems.Proofs.AgeSedationCrossings

/- PMC12120960 · Statistical analysis and Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12120960/ -/
theorem solution_inverse (a b x z : ℝ) (hb : 0 < b) :
    level a b x z ↔ x=(z-a)/b := by
  unfold level
  rw [eq_div_iff hb.ne']
  constructor <;> intro h <;> nlinarith

theorem solution_quantile_order (a b x y u v : ℝ) (hb : 0 < b)
    (hx : level a b x u) (hy : level a b y v) :
    (x < y ↔ u < v) := by
  unfold level at *
  rw [← hx, ← hy, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hb]

theorem solution_global_unique (f : ℝ × ℝ → ℝ)
    (h : ∀ x y, x ≠ y → f x + f y < 2*f (((x.1+y.1)/2),((x.2+y.2)/2)))
    (x y : ℝ × ℝ) (hx : ∀ z, f z ≤ f x) (hy : ∀ z, f z ≤ f y) : x = y := by
  by_contra ne
  have hh := h x y ne
  linarith [hx ((x.1+y.1)/2,(x.2+y.2)/2),hy ((x.1+y.1)/2,(x.2+y.2)/2)]

theorem solution_negative_curvature (u v p q r t : ℝ)
    (hp : 0 < p) (hq : 0 < q) (hrt : r ≠ t) (h : u ≠ 0 ∨ v ≠ 0) :
    0 < p*(u+r*v)^2 + q*(u+t*v)^2 := by
  by_cases h1 : u+r*v = 0
  · have h2 : u+t*v ≠ 0 := by
      intro hz
      have hv : v = 0 := (mul_eq_zero.mp (show (r-t)*v = 0 by nlinarith)).resolve_left (sub_ne_zero.mpr hrt)
      rw [hv,mul_zero,add_zero] at h1
      exact h.elim (fun a => a h1) (fun a => a hv)
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hq (sq_pos_of_ne_zero h2))
  · exact add_pos_of_pos_of_nonneg (mul_pos hp (sq_pos_of_ne_zero h1)) (by positivity)

theorem solution_younger_crossover :
    ((35+35+33+31+33+37+37+37+37 : ℝ) / 200) / 9 = (7/40) ∧
    (((35/200-(7/40))^2+(35/200-(7/40))^2+(33/200-(7/40))^2+(31/200-(7/40))^2+(33/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2 : ℝ) / 8) = (1/8000) := by norm_num

theorem solution_older_crossover :
    ((33+29+33+33+33+35+31+33+33 : ℝ) / 200) / 9 = (293/1800) ∧
    (((33/200-(293/1800))^2+(29/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2+(35/200-(293/1800))^2+(31/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2 : ℝ) / 8) = (1/14400) := by norm_num

theorem solution_youngerTrim_crossover :
    ((35+35+33+31+33+37+37+37+37 : ℝ) / 200) / 9 = (7/40) ∧
    (((35/200-(7/40))^2+(35/200-(7/40))^2+(33/200-(7/40))^2+(31/200-(7/40))^2+(33/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2+(37/200-(7/40))^2 : ℝ) / 8) = (1/8000) := by norm_num

theorem solution_olderTrim_crossover :
    ((33+29+33+33+33+35+31+33+33 : ℝ) / 200) / 9 = (293/1800) ∧
    (((33/200-(293/1800))^2+(29/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2+(35/200-(293/1800))^2+(31/200-(293/1800))^2+(33/200-(293/1800))^2+(33/200-(293/1800))^2 : ℝ) / 8) = (1/14400) := by norm_num

theorem solution_younger_older_50 (x y : ℝ)
    (hx : (171419/1000000) < x ∧ x < (85711/500000)) (hy : (79673/500000) < y ∧ y < (159349/1000000)) :
    (1207/100000) < x-y ∧ x-y < (3019/250000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_younger_older_95 (x y : ℝ)
    (hx : (51071/250000) < x ∧ x < (204287/1000000)) (hy : (35997/200000) < y ∧ y < (44997/250000)) :
    (3037/125000) < x-y ∧ x-y < (12151/500000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_youngerTrim_olderTrim_50 (x y : ℝ)
    (hx : (85329/500000) < x ∧ x < (170661/1000000)) (hy : (159029/1000000) < y ∧ y < (19879/125000)) :
    (5813/500000) < x-y ∧ x-y < (727/62500) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_youngerTrim_olderTrim_95 (x y : ℝ)
    (hx : (103401/500000) < x ∧ x < (41361/200000)) (hy : (18053/100000) < y ∧ y < (180533/1000000)) :
    (26269/1000000) < x-y ∧ x-y < (1051/40000) ∧ y < x := by
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_younger_reported_95 (x : ℝ) (hx : (51071/250000) < x ∧ x < (204287/1000000)) :
    ¬ ((397/2000) ≤ x ∧ x ≤ (399/2000)) := by
  intro h
  linarith

theorem solution_older_reported_95 (x : ℝ) (hx : (35997/200000) < x ∧ x < (44997/250000)) :
    ¬ ((3/16) ≤ x ∧ x ≤ (377/2000)) := by
  intro h
  linarith

theorem solution_youngerTrim_reported_95 (x : ℝ) (hx : (103401/500000) < x ∧ x < (41361/200000)) :
    ¬ ((397/2000) ≤ x ∧ x ≤ (399/2000)) := by
  intro h
  linarith

theorem solution_olderTrim_reported_95 (x : ℝ) (hx : (18053/100000) < x ∧ x < (180533/1000000)) :
    ¬ ((3/16) ≤ x ∧ x ≤ (377/2000)) := by
  intro h
  linarith

theorem solution_two_sided :
    (1226:ℝ)/48620 < 3/100 ∧ (25:ℝ)/1000 < 1226/48620 ∧
    (175:ℝ)/1000 - 293/1800 = 11/900 := by norm_num

theorem solution_age_shift (a b : ℝ) (_h : 0 < b) (e : 0 < a) :
    b < a ↔ b/a < 1 := by
  rw [div_lt_iff₀ e,one_mul]
theorem solution_precise_trim (x y : ℝ)
    (hx : 206802/1000000 < x ∧ x < 206805/1000000)
    (hy : 180530/1000000 < y ∧ y < 180533/1000000) :
    2065/10000 < x ∧ x < 2075/10000 ∧ 1805/10000 < y ∧ y < 1815/10000 := by
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.AgeSedationCrossings
