import BioProblems.Statements.WoundIsingThreshold
open BioProblems.Statements.WoundIsingThreshold

namespace BioProblems.Proofs.WoundIsingThreshold

/- arXiv:q-bio/0610015 · Formulation of the model, mapping without proliferation, Eq. Onsager and threshold figure · https://arxiv.org/abs/q-bio/0610015 -/
theorem solution_balance {r : ℝ} (hr : 0 < r) (m x y : ℕ) :
    rate r x / r^(m+x) = rate r y / r^(m+y) := by
  unfold rate
  rw [pow_add,pow_add]
  field_simp

theorem solution_lattice (n e k t u : ℝ) (h : t = 4*e-2*k+u)
    (g : k = 4*n) : e = t/4+2*n-u/4 := by linarith

theorem solution_interface {q : ℝ} (h : 0 < q) :
    bulk q ≤ 1 ↔ 2*Real.sqrt 2-2 ≤ q := by
  unfold bulk
  rw [div_le_iff₀ (pow_pos h 2)]
  have h₂ : Real.sqrt 2 ^2 = 2 := Real.sq_sqrt (by norm_num)
  have H := Real.sqrt_nonneg 2
  constructor
  · intro v; by_contra! hn
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < 2*Real.sqrt 2+2+q by positivity)]
  · intro v
    nlinarith [mul_nonneg (sub_nonneg.mpr v) (show 0 ≤ 2*Real.sqrt 2+2+q by positivity)]

theorem solution_decreasing {p q : ℝ} (hp : 0 < p) (h : p < q) (hq : q ≤ 1) :
    bulk q < bulk p := by
  unfold bulk
  have g : 0 < q := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show p^2 ≤ q^2 by nlinarith) (by linarith : 0 ≤ 4*(1-q)))
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

theorem solution_inverse {m w q : ℝ} 
    (hm : 1-m^8 = w^2) :
    (q^4*(1-m^8) = 16*(1-q)^2) ↔
      (q^2*w-4*(1-q))*(q^2*w+4*(1-q)) = 0 := by
  rw [hm, ← sub_eq_zero]
  ring_nf

theorem solution_threshold {w : ℝ} (hw : 0 ≤ w) :
    let q := 2/(1+Real.sqrt (1+w))
    0 < q ∧ q ≤ 1 ∧ w*q^2 = 4*(1-q) := by
  have hs : Real.sqrt (1+w) ^ 2 = 1+w := Real.sq_sqrt (by linarith)
  have ht := Real.sqrt_nonneg (1+w)
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · field_simp
    nlinarith

theorem solution_threshold_unique {w p q : ℝ} (hw : 0 ≤ w) (hp : 0 < p)
    (hq : 0 < q) (ha : w*p^2 = 4*(1-p)) (hb : w*q^2 = 4*(1-q)) : p = q := by
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (p-q)*(w*(p+q)+4)=0 by nlinarith)).resolve_right
  positivity

theorem solution_zero_corner : rate (1/2) 0 = 1 ∧ rate (1/2) 4 = 1/16 := by norm_num [rate]

theorem solution_birth {birth x : ℝ} (h : 0 < birth) (hx : 0 < x) :
    x*birth ≠ x*0 := by rw [mul_zero]; exact (mul_pos hx h).ne'

theorem solution_neighbor_repair {n e s : ℕ} (h : n+e+s=4) (he : 0 < e) :
    n ≤ 3 := by omega

theorem solution_density {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 1) :
    0 ≤ 1-(2*c-1)^8 := by
  have h : (2*c-1)^2 ≤ 1 := by nlinarith
  have h₁ : ((2*c-1)^2)^4 ≤ 1 := pow_le_one₀ (sq_nonneg _) h
  rw [← pow_mul] at h₁
  exact sub_nonneg.mpr h₁

end BioProblems.Proofs.WoundIsingThreshold
