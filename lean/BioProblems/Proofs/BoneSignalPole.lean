import BioProblems.Statements.BoneSignalPole

namespace BioProblems.Proofs.BoneSignalPole
open BioProblems.Statements.BoneSignalPole

theorem solution_rise (d a h x y : ℝ) (hd : 0 < d+x) (ha : 0 < a+x)
    (hh : 0 < h) (hxy : x < y) : tSource d a h x < tSource d a h y := by
  have hu : 0 < h+d+x := by linarith
  have hv : 0 < h+d+y := by linarith
  have h1 : (d+x)/(h+d+x) < (d+y)/(h+d+y) := by
    rw [div_lt_div_iff₀ hu hv]
    nlinarith
  unfold tSource
  rw [mul_div_right_comm,mul_div_right_comm (d+y)]
  exact mul_lt_mul_of_pos_right h1 ha |>.trans
    (mul_lt_mul_of_pos_left (by linarith) (div_pos (by linarith) hv))

theorem solution_propagate (u v x y a b : ℝ) (h : u < v) (k : x ≤ y)
    (ha : 0 ≤ a) (hb : 0 < b) : (u+a*x)/b < (v+a*y)/b := by
  exact div_lt_div_of_pos_right (add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left k ha)) hb

theorem solution_threshold (x k T : ℝ) (ht : 0 < T) : x/T-1 < k ↔ x < (k+1)*T := by
  rw [sub_lt_iff_lt_add,div_lt_iff₀ ht]

theorem solution_upstream (x y k V : ℝ) (hk : 0 < k) (hv : 0 < V)
    (hxy : x < y) (hy : y < k) : V*x/(k-x) < V*y/(k-y) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hxy.trans hy)) (sub_pos.mpr hy)]
  linarith [mul_pos (mul_pos hv hk) (sub_pos.mpr hxy)]

theorem solution_no_finite (x k V : ℝ) (hk : 0 < k) (hv : 0 < V) :
    x*(k-k) ≠ V*k := by rw [sub_self,mul_zero]; exact (mul_pos hv hk).ne

theorem solution_stationary (d u v : ℝ) (hd : 0 < d) :
    d*(1-u)+v=0 ↔ u=1+v/d := by
  rw [← sub_eq_iff_eq_add',eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

theorem solution_transient_budget (b t : ℝ) (hb : b ≤ 0.323)
    (ht : t ≤ 1/702.3+1/332.3+1/166.3) (hp : 0 ≤ t) :
    0.000032/0.036 + 0.023*b*t < 0.002 := by
  linarith [mul_le_mul_of_nonneg_right hb hp]

theorem solution_upper_faces (d g n m w u v : ℝ)
    (hd : d ≤ 0.025068) (hg : g ≤ 0.0279) (hn : n ≤ 1.002) (hn' : 0 ≤ n)
    (hm : m ≤ 1.002) (hm' : 0 ≤ m) (hw : w ≤ 1.002) (hw' : 0 ≤ w)
    (hu : u ≤ 0.107) (hv : v ≤ 0.197) :
    d*n-0.237*0.107 < 0 ∧
    g*m+0.173*u-0.237*0.197 < 0 ∧ g*w+0.173*v-0.064*0.97 < 0 := by
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

theorem solution_safe (x : ℝ) (hx : x ≤ 0.97) : 0.14 < 0.489-(x/0.72-1) := by
  have h : x/0.72 < 1.349 := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.72)).mpr (by linarith)
  linarith

end BioProblems.Proofs.BoneSignalPole
