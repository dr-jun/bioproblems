import BioProblems.Statements.MembraneReservoirBalance

noncomputable section
namespace BioProblems.Proofs.MembraneReservoirBalance
open BioProblems.Statements.MembraneReservoirBalance

theorem solution_strict {b a n h x y : ℝ} (hb : 0<b) (ha : 0<a) (hh : 0<h)
    (hxy : x<y) (hy : y≤1) (hx : h*x≤n) : gap b a n h x < gap b a n h y := by
  have h0 : 0 < (y-x)*(b+a*((n-h*x)+h*(1-y))) :=
    mul_pos (sub_pos.mpr hxy) (add_pos_of_pos_of_nonneg hb (mul_nonneg ha.le
      (add_nonneg (sub_nonneg.mpr hx) (mul_nonneg hh.le (sub_nonneg.mpr hy)))))
  unfold gap
  linarith only [h0]

theorem solution_exists {b a n h : ℝ} (hb : 0<b) (ha : 0<a) (hh : 0<h) (hn : 0<n) :
    ∃ x ∈ Set.Ioo 0 (min 1 (n/h)), gap b a n h x = 0 := by
  have h0 : gap b a n h 0 < 0 := by simp [gap,ha,hn]
  have hu : 0 < gap b a n h (min 1 (n/h)) := by
    rcases le_total 1 (n/h) with l|l
    · rw [min_eq_left l]; simpa [gap] using hb
    · rw [min_eq_right l]
      have h1 : h*(n/h)=n := by field_simp
      simpa [gap,h1] using mul_pos hb (div_pos hn hh)
  exact intermediate_value_Ioo (lt_min zero_lt_one (div_pos hn hh)).le
    (by unfold gap; fun_prop) ⟨h0,hu⟩

theorem solution_moving_area {S r t : ℝ} (hS : 0<S) (hr : 0<r) (ht : 0<t) (A v : ℝ) :
    v/r-S/r^2*(r*v/S+r^2/(S*t)*(S/r-A)) = -(S/r-A)/t := by field_simp; ring

theorem solution_area_fraction {p q r : ℝ} (hp : 0<p) (hq : 0<q) (hr : 0<r) :
    p/(q+(p/r-q)*(q/(q+9*p/r)))-p/q = (r-p/q)/10 := by
  have h : 0 < q + 9*p/r := by positivity
  have l : q+(p/r-q)*(q/(q+9*p/r)) = (10*p*q)/(q*r+9*p) := by
    field_simp
    ring
  rw [l, div_div_eq_mul_div]
  field_simp
  ring

end BioProblems.Proofs.MembraneReservoirBalance
