import BioProblems.Statements.ECMWaveOrder

open BioProblems.Statements.ECMWaveOrder

/- 10.1098/rspa.2021.0593 · Eq. (1.3), (2.11), (3.22), Conjecture 3.17 and Lemma 3.19.
   Machine-checked component of TrackBEight §1. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.ECMWaveOrder
noncomputable section

-- r=1/c², h=κ/c². At fixed positive v the first component increases with m.
theorem solution_first_order (r s n m M v : ℝ) (hs : 0 ≤ s) (hr : s ≤ r)
    (hn : 0 ≤ n) (hu : n ≤ 1) (hm : m ≤ M) (hM : M ≤ 1) :
    gap n m v r ≤ gap n M v s := by
  have ht : s*(1-M) ≤ r*(1-m) :=
    mul_le_mul hr (by linarith) (by linarith) (by linarith)
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ n*(1-n) by
    exact mul_nonneg hn (by linarith))]

theorem solution_second_order (h k v w : ℝ) (hv : 0 < v) (hw : v ≤ w)
    (hk : 0 ≤ k) (hh : k ≤ h) : -h / v ≤ -k / w := by
  rw [div_le_div_iff₀ hv (by linarith : 0 < w)]
  nlinarith [mul_le_mul hh hw hv.le (by linarith : 0 ≤ h)]

-- Along the comparison solution v=n/2, M' = -2h M(1-M).
theorem solution_barrier_derivative (n m h : ℝ) (hn : 0 ≤ n) (hm : m ≤ 1)
    (ha : 0 ≤ h*m) (hb : 2*h*m ≤ 1) :
    -(1-m) + (1-n)*(2*h*m*(1-m)) ≤ 0 := by
  have hi : (1-n)*(2*h*m) ≤ 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hm)]

theorem solution_half_slope (r n m b : ℝ) (hr : 0 < r) (hn : 0 < n)
    (hb : (1-n)*(1-m) ≤ 1-b) (hc : 4*r*(1-b) ≤ 1) :
    (1/2 : ℝ) ≤ gap n m (n/2) r / (n/2) := by
  rw [le_div_iff₀ (by positivity : 0 < n/2)]
  have h : 4*r*((1-n)*(1-m)) ≤ 1 := by nlinarith
  unfold gap
  nlinarith [mul_le_mul_of_nonneg_left h hn.le]

theorem solution_lower_barrier (d n m r : ℝ) (hd : 0 < d) (hn : 0 < n)
    (hu : n < 1) (hb : d*(1+d) < r*(1-m)) :
    gap n m (d*n*(1-n)) r / (d*n*(1-n)) < d*(1-2*n) := by
  have hp : 0 < n*(1-n) := mul_pos hn (by linarith)
  rw [div_lt_iff₀ (show 0 < d*n*(1-n) by exact mul_pos (by positivity) (by linarith))]
  unfold gap
  have ht : d - r*(1-m) < d^2*(1-2*n) := by nlinarith [mul_pos (sq_pos_of_pos hd) (sub_pos.mpr hu)]
  nlinarith [mul_lt_mul_of_pos_right ht hp]

theorem solution_forbidden_slope (t a : ℝ) (h : 1/4 < a) :
    t*(1-t)-a ≤ 1/4-a ∧ 1/4-a < 0 := by
  constructor <;> nlinarith [sq_nonneg (t-1/2)]

theorem solution_speed_order (A B : ℝ → Prop) (a b : ℝ)
    (ha : leastSpeed A a) (hb : leastSpeed B b) (h : ∀ c, A c → B c) : b ≤ a :=
  hb.2 a ⟨ha.1.1, h a ha.1.2⟩

theorem solution_threshold (A : ℝ → Prop) (b c : ℝ) (hc : 0 < c)
    (he : c^2 = 4*(1-b)) (hw : A c)
    (hl : ∀ d, admissible A d → 4*(1-b) ≤ d^2) : leastSpeed A c := by
  refine ⟨⟨hc, hw⟩, ?_⟩
  intro d hd
  nlinarith [hl d hd, hd.1]

-- The disorder region cannot persist under the two-point boundary data.
-- A positive slope gap entails a negative log-odds gap by the terminal condition.
-- A negative log-odds gap propagates backwards by the sign of the slope gap.
theorem solution_no_separation (q z : ℝ → ℝ) (h0 : z 0 = 0)
    (h1 : q 1 = 0) (hc : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < q t → 0 ≤ z t → q t ≤ q 1)
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, z t < 0 → 0 < q t → z t ≥ z 0 ∨
      ∃ s ∈ Set.Ioo (0:ℝ) 1, s < t ∧ q s = 0 ∧ z s < 0)
    (hz : ∀ s t : ℝ, 0 < s → s < t → t < 1 → q s = 0 → z s < 0 → q t ≤ 0) :
    ∀ t ∈ Set.Ioo (0:ℝ) 1, q t ≤ 0 := by
  intro t ht
  by_contra! hp
  have hn : z t < 0 := by
    by_contra! h
    linarith [hc t ht hp h]
  rcases hd t ht hn hp with h|⟨s,hs,hst,hq,hneg⟩
  · linarith
  · exact not_lt.mpr (hz s t hs.1 hst ht.2 hq hneg) hp

theorem solution_enlarged_range (k b : ℝ) (hb : b < 1)
    (hk : k*b ≤ 2*(1-b)) : 2*(k/(4*(1-b)))*b ≤ 1 := by
  have hp : 0 < 4*(1-b) := by linarith
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hp]
  linarith

end
end BioProblems.Proofs.ECMWaveOrder
