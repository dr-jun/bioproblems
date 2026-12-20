import BioProblems.Statements.LungEndemicBranch
open BioProblems.Statements.LungEndemicBranch

/- Equations (2)–(3), D1, printed starred state, R0, Theorems 3.1–3.3 and 5.1.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10939278.1/PMC10939278.1.xml -/
namespace BioProblems.Proofs.LungEndemicBranch
noncomputable section

theorem solution_necessity (μ T C D I Z : ℝ) (ht : 0 < T) (hc : 0 < C)
    (h : equilibrium μ T C D I Z) :
    D=C ∧ T=1-C ∧ μ=C*(1+C) ∧ μ < 2 := by
  obtain ⟨a,b,c,_,_⟩ := h
  have h1 := (mul_eq_zero.mp a).resolve_left ht.ne'
  have h2 := (mul_eq_zero.mp b).resolve_left hc.ne'
  have he : D = C := by linarith
  rw [he] at c
  exact ⟨he,by linarith,by linarith,by nlinarith⟩
theorem solution_no_endemic : 1 < (4:ℝ)/(1*(1/2+1/2)) ∧
    ¬ ∃ T C D I Z, 0 < T ∧ 0 < C ∧ equilibrium 4 T C D I Z := by
  refine ⟨by norm_num,?_⟩
  rintro ⟨T,C,D,I,Z,ht,hc,h⟩
  linarith [(solution_necessity _ _ _ _ _ _ ht hc h).2.2.2]
theorem solution_repaired (μ : ℝ) (hp : 0 < μ) (hl : μ < 2) :
    ∃ T C D I Z, 0 < T ∧ 0 < C ∧ 0 < D ∧ 0 < I ∧ 0 < Z ∧ equilibrium μ T C D I Z := by
  obtain ⟨c,⟨l,r⟩,e⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    (show ContinuousOn (fun c : ℝ => c*(1+c)) (Set.Icc 0 1) by fun_prop)
    (show μ ∈ Set.Icc (0*(1+0)) (1*(1+1)) by constructor <;> linarith)
  change c*(1+c)=μ at e
  have h : 0 < c := by nlinarith
  refine ⟨1-c,c,c,c/2,c/2,by nlinarith,h,h,by positivity,by positivity,?_⟩
  unfold equilibrium
  refine ⟨by ring,by ring,by linarith,rfl,rfl⟩
theorem solution_chain_error :
    let L : ℝ → ℝ := fun z => (z-1)/z*(1-z)
    L 2 ≠ 0 ∧ ∀ z : ℝ, 0 < z → L z = -(z-1)^2/z := by
  intro L
  refine ⟨by norm_num [L],?_⟩
  intro z hz
  unfold L
  field_simp
  ring

theorem solution_entropy (t c d u v w a b p q : ℝ)
    (ht : 0 < t) (hc : 0 < c) (hd : 0 < d) :
    (1-u/t)*(t*(-a*(t-u)-p*(c-v))) +
    (1-v/c)*(c*(p*(t-u)+q*(d-w))) +
    (1-w/d)*((b+q*v)*w-(b+q*c)*d) =
    -a*(t-u)^2-(b+q*v)*(d-w)^2/d := by
  field_simp
  ring

theorem solution_compatibility (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    (h : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    f 0 = 0 :=
  tendsto_nhds_unique (hf.continuousWithinAt (s := Set.Ioi 0)) h

theorem solution_positive_incompatibility :
    equilibrium (21/16) (1/4) (3/4) (3/4) (3/8) (3/8) ∧
    (1:ℝ) < 21/16 ∧ (3/8:ℝ) - 3/4 ≠ 0 := by norm_num [equilibrium]

end
end BioProblems.Proofs.LungEndemicBranch
