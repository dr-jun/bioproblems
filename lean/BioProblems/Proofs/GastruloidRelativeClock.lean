import BioProblems.Statements.GastruloidRelativeClock
open BioProblems.Statements.GastruloidRelativeClock

namespace BioProblems.Proofs.GastruloidRelativeClock

/- PMC13756060 · STAR Methods, Equations 1–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13756060/ -/
theorem solution_cancel {n : ℕ} (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    ∑ i, move W x i = 0 := by
  unfold move
  rw [Finset.sum_sub_distrib,Finset.sum_comm]
  exact sub_self _

theorem solution_total {n : ℕ} (W : Fin n → Fin n → ℝ) (g x : Fin n → ℝ) :
    ∑ i, velocity W g x i = ∑ i, g i*x i := by
  unfold velocity
  rw [Finset.sum_add_distrib,solution_cancel,add_zero]

theorem solution_frequency {n : ℕ} (W : Fin n → Fin n → ℝ) (g x : Fin n → ℝ)
    (i : Fin n) (s : ℝ) (hs : 0 < s) (u v : ℝ → ℝ) (t : ℝ)
    (hx : u t=x i) (hN : v t=s) (hu : HasDerivAt u (velocity W g x i) t)
    (hv : HasDerivAt v (∑ j,velocity W g x j) t) :
    HasDerivAt (fun z => u z/v z)
      (x i/s*(g i - ∑ j,g j*(x j/s)) + move W (fun j => x j/s) i) t := by
  have hh := hu.div hv (by rw [hN];exact hs.ne')
  rw [hx,hN,solution_total] at hh
  convert hh using 1 <;> try rfl
  unfold velocity move
  simp only [← mul_div_assoc,← Finset.sum_div]
  field_simp
  ring

theorem solution_mass {n : ℕ} (W : Fin n → Fin n → ℝ) (g p : Fin n → ℝ)
    (hp : (∑ i,p i) = 1) :
    (∑ i, (p i*(g i-∑ j,g j*p j) + move W p i)) = 0 := by
  rw [Finset.sum_add_distrib,solution_cancel,add_zero]
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul]
  apply sub_eq_zero.mpr
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem solution_neutral {n : ℕ} (g p : Fin n → ℝ) :
    (∀ i, p i*(g i-∑ j,g j*p j)=0) ↔
      (∀ i, p i ≠ 0 → g i = ∑ j,g j*p j) := by
  simp only [mul_eq_zero,sub_eq_zero]
  exact forall_congr' fun _ => or_iff_not_imp_left

theorem solution_shift {n : ℕ} (g p : Fin n → ℝ)
    (hp : (∑ i,p i) = 1) (c : ℝ) (i : Fin n) :
    p i*(g i+c-∑ j,(g j+c)*p j) = p i*(g i-∑ j,g j*p j) := by
  simp_rw [add_mul,Finset.sum_add_distrib,← Finset.mul_sum,hp]
  ring

theorem solution_rank (u v x y : ℝ) : (u*x)*(v*y)-(u*y)*(v*x)=0 := by ring

theorem solution_clock {n m : ℕ} (a b : Fin n → ℝ) (u v : Fin m → ℝ)
    (j : Fin m) (_hu : 0 < u j) (hv : 0 < v j)
    (h : ∀ i k, a i*u k=b i*v k) :
    ∀ i, b i = a i*(u j/v j) := by
  intro i
  rw [← mul_div_assoc,eq_div_iff hv.ne']
  exact (h i j).symm

theorem solution_period (x y c : ℝ) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    (2*Real.pi/(c*x))/(2*Real.pi/(c*y)) = y/x := by
  have h := Real.pi_pos
  field_simp

theorem solution_factor {n m : ℕ} (A : Fin n → Fin m → ℝ) (i : Fin n) (j : Fin m)
    (h : A i j ≠ 0) (hm : ∀ k l, A k l * A i j = A k j * A i l) :
    ∃ a : Fin n → ℝ, ∃ b : Fin m → ℝ, ∀ k l, A k l = a k*b l := by
  refine ⟨fun k => A k j,fun l => A i l/A i j,fun k l => ?_⟩
  rw [← mul_div_assoc,eq_div_iff h,hm]

theorem solution_lifetime (g : ℝ) (hg : 0 < g) :
    Real.exp (-g*(Real.log 2/g))=1/2 ∧ Real.exp (-g*g⁻¹) ≠ 1/2 := by
  rw [neg_mul, mul_div_cancel₀ _ hg.ne',Real.exp_neg,Real.exp_log (by norm_num),
    neg_mul,mul_inv_cancel₀ hg.ne',Real.exp_neg,one_div]
  refine ⟨rfl,?_⟩
  have h := Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)
  exact fun he => (by linarith [inv_injective he] : False)

end BioProblems.Proofs.GastruloidRelativeClock
