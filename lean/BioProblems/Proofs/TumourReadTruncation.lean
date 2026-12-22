import BioProblems.Statements.TumourReadTruncation

noncomputable section
namespace BioProblems.Proofs.TumourReadTruncation
open BioProblems.Statements.TumourReadTruncation

theorem solution_normalization (a : ℝ) (ha : 0 < a) :
    printed a = 1 ↔ a = 1/2 := by
  rw [printed,retained,div_eq_iff ha.ne']
  constructor <;> intro e <;> linarith

theorem solution_printed_failure :
    printed (11/16) = 5/11 ∧ (2:ℝ)*inverseRate (11/16) = 32/5 ∧
    inverseRate (11/16) = 16/5 ∧ (3*(4/16)+4*(1/16))/(4*(5/16):ℝ)=4/5 := by
  norm_num [printed,retained,inverseRate]

theorem solution_tail {ι : Type} (s : Finset ι) (w : ι → ℝ) (a : ℝ)
    (h : (∑ i ∈ s, w i) = retained a) (ha : a < 1) :
    (∑ i ∈ s, w i / retained a) = 1 ∧
    retained a * inverseRate a = 1 := by
  have hp : retained a ≠ 0 := (sub_pos.mpr ha).ne'
  rw [← Finset.sum_div, h, div_self hp, inverseRate, mul_one_div, div_self hp]
  exact ⟨rfl,rfl⟩

theorem solution_shift (p d tail boundary : ℝ) (h : 0 < p) (h1 : p < 1)
    (hd : 0 < d) (hb : 0 < boundary) (ht : 0 ≤ tail) :
    d*p < d*p*(tail+boundary)/(tail+p*boundary) := by
  rw [lt_div_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left
    (add_lt_add_right (by nlinarith : p * boundary < boundary) tail) (by positivity)

theorem solution_weight_order {ι : Type} (s : Finset ι) (x u v : ι → ℝ)
    (hu : 0 < ∑ i ∈ s, u i) (hv : 0 < ∑ i ∈ s, v i)
    (h : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (x i-x j)*(v i*u j-u i*v j))
    (a b : ι) (ha : a ∈ s) (hb : b ∈ s)
    (hab : 0 < (x a-x b)*(v a*u b-u a*v b)) :
    meanAt s x u < meanAt s x v := by
  have hp : 0 < ∑ i ∈ s, ∑ j ∈ s, (x i-x j)*(v i*u j-u i*v j) := by
    apply Finset.sum_pos' (fun i hi => Finset.sum_nonneg (h i hi))
    exact ⟨a,ha,Finset.sum_pos' (h a ha) ⟨b,hb,hab⟩⟩
  have he (i j : ι) : (x i-x j)*(v i*u j-u i*v j) =
      x i*v i*u j - x i*u i*v j - v i*(x j*u j) + u i*(x j*v j) := by ring
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul] at hp
  rw [meanAt,meanAt,div_lt_div_iff₀ hu hv]
  linarith

theorem solution_inverse (p n r : ℝ) (hn : 3 < n) (hr : 0 ≤ r) :
    4*r*(1-p) = (n-3)*p ↔ p = 4*r/(n-3+4*r) := by
  rw [eq_div_iff (by linarith : n-3+4*r ≠ 0)]
  constructor <;> intro e <;> linarith

theorem solution_detected_law (p : ℝ) (hp : 0 < p) (hu : p < 1) :
    let a := 4*p^3*(1-p)
    let b := p^4
    (3*a+4*b)/(4*(a+b)) = (3-2*p)/(4-3*p) ∧
    p < (3*a+4*b)/(4*(a+b)) := by
  dsimp only
  have h : 0 < 4*p^3*(1-p)+p^4 := by
    have h₀ : 0 < 1-p := by linarith
    positivity
  have hd : 0 < 4-3*p := by linarith
  have e : (3*(4*p^3*(1-p))+4*p^4)/(4*(4*p^3*(1-p)+p^4)) = (3-2*p)/(4-3*p) := by
    rw [div_eq_div_iff (by positivity) hd.ne']
    ring
  rw [e,lt_div_iff₀ hd]
  exact ⟨rfl,by nlinarith [sq_pos_of_pos (sub_pos.mpr hu)]⟩

theorem solution_pv_recovery (p m : ℝ) (hu : p < 1) (hm : 3/4 < m) :
    m=(3-2*p)/(4-3*p) ↔ p=(4*m-3)/(3*m-2) := by
  rw [eq_div_iff (by linarith : 4-3*p ≠ 0),eq_div_iff (by linarith : 3*m-2 ≠ 0)]
  constructor <;> intro h <;> linarith

theorem solution_scale (n a : ℝ) (ha : a < 1) :
    n/retained a = inverseRate a ↔ n=1 := by
  rw [inverseRate,div_left_inj' (show retained a ≠ 0 from (sub_pos.mpr ha).ne')]

end BioProblems.Proofs.TumourReadTruncation
