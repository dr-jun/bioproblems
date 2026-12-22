import BioProblems.Statements.FourfoldAngle
open BioProblems.Statements.FourfoldAngle

namespace BioProblems.Proofs.FourfoldAngle

/- 1609.08696 · Eqs c1–c2, cond1–cond3, Fig example and proof:calc · https://arxiv.org/src/1609.08696 -/
open Real
theorem solution_frame (x y a b : ℝ) :
    sqSize (force x a + force y b) = cost (y-x) a b := by
  let u := 1+cos (y-x)-b*sin (y-x)
  let v := a+sin (y-x)+b*cos (y-x)
  have hx := sin_sq_add_cos_sq x
  have hu : u = (force x a + force y b).1*cos x + (force x a + force y b).2*sin x := by
    simp only [u,force,Prod.fst_add,Prod.snd_add,cos_sub,sin_sub]
    linear_combination -hx
  have hv : v = (force x a + force y b).2*cos x - (force x a + force y b).1*sin x := by
    simp only [v,force,Prod.fst_add,Prod.snd_add,cos_sub,sin_sub]
    linear_combination -a*hx
  change sqSize _ = u^2+v^2
  rw [hu,hv]
  unfold sqSize
  generalize (force x a + force y b).1 = p
  generalize (force x a + force y b).2 = q
  linear_combination -(p^2+q^2)*hx
theorem solution_projection (a b c s : ℝ) (hu : s^2+c^2=1)
    (h : (1+c-b*s)^2 + (a+s+b*c)^2 ≤ 1) :
    c+a*s ≤ 0 ∧ c-b*s ≤ 0 ∧ ¬(c+a*s=0 ∧ c-b*s=0) := by
  have g : (1+c+a*s)^2+(b-s+a*c)^2 ≤ 1 := by
    linear_combination h + (a^2-b^2)*hu
  refine ⟨by nlinarith [sq_nonneg (b-s+a*c),sq_nonneg (c+a*s)],
    by nlinarith [sq_nonneg (a+s+b*c),sq_nonneg (c-b*s)],?_⟩
  rintro ⟨ha,hb⟩
  have hv : a+s+b*c=0 := by
    have he : 1+c-b*s=1 := by linarith
    rw [he] at h
    nlinarith
  have hc : c=1 := by
    linear_combination ha-c*hb+hu-s*hv
  have hs : s=0 := by nlinarith
  rw [hs] at ha
  linarith
theorem solution_angular (d a : ℝ) (hd : 0 ≤ d) (h : cos d+a*sin d ≤ 0) :
    π/2 + arctan a ≤ d ∧ (π/2 + arctan a = d → cos d+a*sin d=0) := by
  have hc : cos (d-arctan a)=(cos d+a*sin d)*cos (arctan a) := by
    rw [cos_sub,cos_arctan,sin_arctan]; ring
  have hp := cos_arctan_pos a
  constructor
  · by_contra! hlt
    have h₁ := cos_pos_of_mem_Ioo (show d-arctan a ∈ Set.Ioo (-(π/2)) (π/2) from
      ⟨by linarith [arctan_lt_pi_div_two a],by linarith⟩)
    rw [hc] at h₁
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hp.le)) h₁
  · intro he
    rw [show d-arctan a=π/2 by linarith,cos_pi_div_two] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right hp.ne'
theorem solution_pair_strict (d a b : ℝ) (hd : 0 ≤ d) (h : cost d a b ≤ 1) :
    π + arctan a - arctan b < 2*d := by
  obtain ⟨u,v,w⟩ := solution_projection a b _ _ (sin_sq_add_cos_sq d) h
  obtain ⟨ha,ga⟩ := solution_angular d a hd u
  obtain ⟨hb,gb⟩ := solution_angular d (-b) hd (by linarith)
  rw [arctan_neg] at hb gb
  by_contra! he
  exact w ⟨ga (by linarith),by linarith [gb (by linarith)]⟩
theorem solution_equilibrium (x y z w a b c d : ℝ)
    (h₁ : x ≤ y) (h₂ : y ≤ z) (h₃ : z ≤ w) (h₄ : w ≤ x+2*π)
    (bal : force x a + force y b + force z c + force w d = 0) :
    1 < sqSize (force x a + force y b) ∨ 1 < sqSize (force y b + force z c) := by
  by_contra! hn
  obtain ⟨f,g⟩ := hn
  have negsq (u v : ℝ × ℝ) (h : u+v=0) (h0 : sqSize u ≤ 1) : sqSize v ≤ 1 := by
    have hv : v = -u := eq_neg_of_add_eq_zero_left (by rw [add_comm,h])
    simpa [hv,sqSize] using h0
  have j := negsq (force x a+force y b) (force z c+force w d) (by rw [← add_assoc];exact bal) f
  have k := negsq (force y b+force z c) (force w d+force (x+2*π) a) (by
    rw [show force (x+2*π) a=force x a by simp [force]]
    rw [← bal]
    abel) g
  rw [solution_frame] at f g j k
  linarith [solution_pair_strict _ _ _ (sub_nonneg.mpr h₁) f,
    solution_pair_strict _ _ _ (sub_nonneg.mpr h₂) g,
    solution_pair_strict _ _ _ (sub_nonneg.mpr h₃) j,
    solution_pair_strict _ _ _ (sub_nonneg.mpr h₄) k]
theorem solution_moving :
    let a : ℝ × ℝ := (12/13,-5/13)
    let b : ℝ × ℝ := (24/25,-7/25)
    let c : ℝ × ℝ := (24/25,7/25)
    let d : ℝ × ℝ := (12/13,5/13)
    sqSize a=1 ∧ sqSize b=1 ∧ sqSize c=1 ∧ sqSize d=1 ∧ 0 < (a+b+c+d).1 ∧ moving a b c d 1 := by
  norm_num [sqSize,moving]
theorem solution_anisotropic :
    moving (1,0) (0,1) (-1,0) (0,-1) 2 := by norm_num [moving,sqSize]
theorem solution_scale_split (a b c d : ℝ × ℝ) (h : a+b+c+d=0) :
    sqSize (a+b-c-d) = 4*sqSize (a+b) ∧ sqSize (b+c-a-d) = 4*sqSize (b+c) := by
  have h₁ : a+b-c-d = (a+b)+(a+b) := by
    calc
      _ = (a+b)+(a+b)-(a+b+c+d) := by abel
      _ = _ := by rw [h,sub_zero]
  have h₂ : b+c-a-d = (b+c)+(b+c) := by
    calc
      _ = (b+c)+(b+c)-(a+b+c+d) := by abel
      _ = _ := by rw [h,sub_zero]
  rw [h₁,h₂]
  simp only [sqSize,Prod.fst_add,Prod.snd_add]
  constructor <;> ring
theorem solution_split_speed (g f mu : ℝ) (hm : 0 < mu) :
    0 < (f-2*g)/mu ↔ 2*g < f := by rw [lt_div_iff₀ hm,zero_mul,sub_pos]

end BioProblems.Proofs.FourfoldAngle
