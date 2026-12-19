import BioProblems.Statements.TumourImmuneInvasion

open BioProblems.Statements.TumourImmuneInvasion

/- nondim-model, nondim-noflux, thm:tumour-free-threshold, prop:coexistence-equilibria
   https://arxiv.org/src/2607.03813 -/
namespace BioProblems.Proofs.TumourImmuneInvasion
noncomputable section

theorem solution_threshold (s d D : ℝ) (hd : 0<d) (hD : 0<D) :
    (∀ q : ℝ, 0 ≤ q → growthMode s d D q < 0) ↔ d<s := by
  unfold growthMode
  constructor
  · intro h
    have H := h 0 le_rfl
    have hi : 1 < s/d := by linarith
    simpa using (lt_div_iff₀ hd).mp hi
  · intro h q hq
    have hi : 1 < s/d := (lt_div_iff₀ hd).mpr (by simpa using h)
    linarith [mul_nonneg hD.le hq]

theorem solution_boundary (d D : ℝ) (hd : 0<d) :
    growthMode d d D 0=0 ∧ ∀ s<d, 0<growthMode s d D 0 := by
  constructor
  · simp [growthMode,hd.ne']
  · intro s hs
    have hi : s/d < 1 := (div_lt_iff₀ hd).mpr (by simpa using hs)
    unfold growthMode
    linarith

theorem solution_signal (l w a g x : ℝ) (hl : 0<l) :
    a*x+g*x*(1-x)-l*w=0 ↔ w=signal a g x/l := by
  unfold signal
  rw [eq_div_iff hl.ne']
  constructor <;> intro h <;> linarith

theorem solution_coexist (s t d b a g l x : ℝ) (hl : 0<l) (hy : 0 ≤ signal a g x) :
    s+t*(signal a g x/l)/(1+signal a g x/l)-(d+b*x)*(1-x)=0 ↔
    polyCo s t d b a g l x=0 := by
  have h : 0<1+signal a g x/l := by positivity
  have hsum : 0 < l+signal a g x := by positivity
  have hf : (s+t*(signal a g x/l)/(1+signal a g x/l)-(d+b*x)*(1-x))*
      (l+signal a g x)=polyCo s t d b a g l x := by
    unfold polyCo
    field_simp [hsum.ne']
    ring
  rw [← hf, mul_eq_zero, or_iff_left (by positivity : l+signal a g x≠0)]

theorem solution_existence (s t d b a g l : ℝ) (h : s<d) (hl : 0<l)
    (hr : 0<s*(l+a)+t*a) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, polyCo s t d b a g l x=0 := by
  have hc : Continuous (polyCo s t d b a g l) := by
    unfold polyCo signal
    fun_prop
  have h0 : polyCo s t d b a g l 0<0 := by
    simpa [polyCo,signal] using mul_neg_of_neg_of_pos (sub_neg.mpr h) hl
  have h1 : 0<polyCo s t d b a g l 1 := by simpa [polyCo,signal] using hr
  exact intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn ⟨h0,h1⟩

theorem solution_neutral_example (u : ℝ) (h : 0<u) : u*(1-u-1)<0 := by nlinarith

theorem solution_coexistence_counterexample :
    (0.5:ℝ)<1 ∧ 0 < polyCo 0.5 0 1 0 0 0 1 1 ∧
    polyCo 0.5 0 1 0 0 0 1 0.5=0 ∧
    ¬ ∃ u v w : ℝ, 0<w ∧ 0*u+0*u*v-1*w=0 := by
  refine ⟨by norm_num,by norm_num [polyCo,signal],by norm_num [polyCo,signal],?_⟩
  rintro ⟨u,v,w,h,g⟩
  linarith

theorem solution_strict_signal (a g u l : ℝ) (ha : 0 ≤ a) (hg : 0 ≤ g)
    (hl : 0<l) (hu : u ∈ Set.Ioo (0:ℝ) 1) :
    0 < signal a g u / l ↔ 0 < a+g := by
  have hi := hu.1
  have hj := sub_pos.mpr hu.2
  unfold signal
  rw [div_pos_iff_of_pos_right hl,mul_pos_iff_of_pos_left hi]
  constructor
  · intro h
    nlinarith [mul_nonneg hg hi.le]
  · intro h
    rcases hg.eq_or_lt with he|he
    · simpa [← he] using h
    exact add_pos_of_nonneg_of_pos ha (mul_pos he hj)

end
end BioProblems.Proofs.TumourImmuneInvasion
