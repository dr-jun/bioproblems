import BioProblems.Statements.SkinBarrierTransport
open BioProblems.Statements.SkinBarrierTransport

namespace BioProblems.Proofs.SkinBarrierTransport

/- PMC12212249 · Eqs. (4)–(7), barrier measurements and permeability · https://pmc.ncbi.nlm.nih.gov/articles/PMC12212249/ -/
theorem solution_calibration (d i j b t a c : ℝ) (ha : 0 < a) (ht : 0 < t) (h : b < i) :
    perm d (a*i+c) (a*j+c) (a*b+c) t = perm d i j b t := by
  have h1 : a*i+c-(a*b+c) = a*(i-b) := by ring
  have h2 := sub_pos.mpr h
  unfold perm
  rw [h1]
  field_simp
  ring

theorem solution_inverse (d i b t p : ℝ) (hd : 0 < d) (ht : 0 < t) (h : b < i) :
    perm d i (i+4*t*(i-b)*p/d) b t = p := by
  have := sub_pos.mpr h
  unfold perm
  field_simp
  ring

theorem solution_slab (x y h u z : ℝ) (hy : 0 < y) (hu : 0 < u) :
    level x y h u h ≤ level x y h u z ∧
    (0 ≤ level x y h u h ↔ y*h^2 ≤ 2*u*x) := by
  unfold level
  constructor
  · field_simp
    nlinarith [mul_nonneg hy.le (sq_nonneg (h-z))]
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    constructor <;> intro hh <;> linarith

theorem solution_two_minima :
    level 1 1 1 1 1 = 1/2 ∧ level 1 (3/2) 1 1 1 = 1/4 := by norm_num [level]

end BioProblems.Proofs.SkinBarrierTransport
