import BioProblems.Statements.AcidResistanceEquilibria

open BioProblems.Statements.AcidResistanceEquilibria

/- eq:model through eq:avgdeath, equilibria and numerical simulations, regimes A and B
   https://arxiv.org/src/2511.05546 -/
namespace BioProblems.Proofs.AcidResistanceEquilibria
noncomputable section

theorem solution_root (s m v x : ℝ) (_hm : 0 < m) (_hv : 0 < v)
    (h0 : 0<x) (h1 : x<1) :
    fx s m v x=0 ↔ s=v/(1-x)-m/x := by
  unfold fx
  rw [eq_sub_iff_add_eq,eq_div_iff (sub_pos.mpr h1).ne']
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_unique (s m v x y : ℝ) (hm : 0 < m) (hv : 0 < v)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1)
    (h : fx s m v x=0) (k : fx s m v y=0) : x=y := by
  rw [solution_root s m v x hm hv hx.1 hx.2] at h
  rw [solution_root s m v y hm hv hy.1 hy.2] at k
  have go : StrictMonoOn (fun z : ℝ => v/(1-z)-m/z) (Set.Ioo 0 1) := by
    intro a ha b hb hab
    exact sub_lt_sub (div_lt_div_of_pos_left hv (sub_pos.mpr hb.2) (by linarith))
      (div_lt_div_of_pos_left hm ha.1 hab)
  exact go.injOn hx hy (h.symm.trans k)

theorem solution_misprints :
    (1:ℝ)<(Real.sqrt 5+3)/2 ∧ (1:ℝ)-1/((1:ℝ)/2) < 0 ∧
    1/2*(1+1/2/4:ℝ)≠1/2*(1-1/2) := by
  refine ⟨?_,by norm_num,by norm_num⟩
  linarith [Real.sqrt_nonneg 5]

theorem solution_logistic (r d n : ℝ) (hr : 0<r) (hn : 0<n) :
    r*n*(1-n)-d*n=0 ↔ n=1-d/r := by
  rw [show (n=1-d/r) ↔ (1-n=d/r) by constructor <;> intro h <;> linarith, eq_div_iff hr.ne']
  rw [show r*n*(1-n)-d*n=(r*(1-n)-d)*n by ring,mul_eq_zero,or_iff_left hn.ne']
  constructor <;> intro h <;> linarith

theorem solution_acid (p k b g h x n : ℝ) (hk : 0<k) (hh : 1<h) (hn : 0<n) :
    clearance p k b g h x n=0 ↔ p*n*(1+b*x)*k*(1+n/4)=g*(h-1)*(k+h) := by
  have hh0 : 0<h := by linarith
  unfold clearance
  field_simp
  constructor <;> intro H <;> linarith

theorem solution_triple (F : ℝ → ℝ) (a b c d : ℝ) (hf : Continuous F)
    (hab : a<b) (hbc : b<c) (hcd : c<d)
    (ha : 0<F a) (hb : F b<0) (hc : 0<F c) (hd : F d<0) :
    (∃ x ∈ Set.Ioo a b, F x=0) ∧ (∃ x ∈ Set.Ioo b c, F x=0) ∧
    (∃ x ∈ Set.Ioo c d, F x=0) := by
  exact ⟨intermediate_value_Ioo' hab.le hf.continuousOn ⟨hb,ha⟩,
    intermediate_value_Ioo hbc.le hf.continuousOn ⟨hb,hc⟩,
    intermediate_value_Ioo' hcd.le hf.continuousOn ⟨hd,hc⟩⟩

theorem solution_no_reverse :
    fx 0 1 0 1=0 ∧ clearance 1 1 0 (3/16) 2 1 (1/2)=0 ∧
    (1:ℝ)/2*(1-1/2)-1/2*1/2=0 ∧ (1:ℝ)/2<1 ∧
    (1:ℝ)/2*(1-1/2)≠3/16*(2-1)*(1+2) := by norm_num [fx,clearance]

theorem solution_extinction_sign (r d : ℝ) (hd : 0<d) :
    (r/d<1 ↔ r-d<0) ∧ (1<r/d ↔ 0<r-d) := by
  rw [div_lt_iff₀ hd,lt_div_iff₀ hd]
  constructor <;> constructor <;> intro h <;> linarith

end
end BioProblems.Proofs.AcidResistanceEquilibria
