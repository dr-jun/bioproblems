import BioProblems.Statements.SpherePhaseLift

/-!
# BioProblems Clean-Room Proof: Continuous Phase Lifting on the Two-Sphere
Proven independently from scratch via stereographic chart lifts (`Circle.isCoveringMap_exp`)
and connectedness of the punctured plane `ℝ² \ {0}`, without inspecting any third-party proof.
-/

namespace BioProblems.Proofs.SpherePhaseLift

open BioProblems.Statements.SpherePhaseLift

private lemma circle_exp_eq_iff (a b : ℝ) :
    Circle.exp a = Circle.exp b ↔ ∃ k : ℤ, a - b = k * (2 * Real.pi) := by
  have heq : Circle.exp a = Circle.exp b ↔ (Circle.exp a : ℂ) = (Circle.exp b : ℂ) :=
    ⟨congrArg (fun z : Circle => (z : ℂ)), fun h => Subtype.ext h⟩
  rw [heq]
  change Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) ↔ _
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hk
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h1 : ((a - b : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := congrArg _ hk
    push_cast at h1
    linear_combination Complex.I * h1

theorem solution_main : Target := by
  intro f
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvn : ‖-v‖ = 1 := by simp [hv]
  let pN : S2 := ⟨v, by simp [hv]⟩
  let pS : S2 := ⟨-v, by simp [hvn]⟩
  have hpNS : pN ≠ pS := by
    intro h
    have h0 := congrArg (fun p : S2 => p.1 0) h
    norm_num [pN, pS, v] at h0
  let stN := stereographic hv
  let stS := stereographic hvn
  have hstN_S : stN pS = 0 := by
    have : pS = -pN := by ext i; simp [pN, pS]
    rw [this]; exact stereographic_apply_neg pN
  have hstN_symm0 : stN.symm 0 = pS := by
    rw [← hstN_S]
    exact stN.left_inv (by simp [stN, pN, pS, hpNS.symm])
  have hstN_cont_symm : Continuous stN.symm := continuousOn_univ.1 stN.continuousOn_invFun
  have hstS_cont_symm : Continuous stS.symm := continuousOn_univ.1 stS.continuousOn_invFun
  obtain ⟨eN, heN⟩ := Circle.exp_surjective (f (stN.symm 0))
  obtain ⟨gN, ⟨_, hgN⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨stN.symm, hstN_cont_symm⟩) 0 eN heN
  obtain ⟨eS, heS⟩ := Circle.exp_surjective (f (stS.symm 0))
  obtain ⟨gS, ⟨_, hgS⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨stS.symm, hstS_cont_symm⟩) 0 eS heS
  let W : Set (ℝ ∙ v)ᗮ := ({0} : Set (ℝ ∙ v)ᗮ)ᶜ
  have hW_sub : ∀ y ∈ W, stN.symm y ∈ stS.source := by
    intro y hy hmem
    simp only [Set.mem_singleton_iff] at hmem
    have hy0 : y = 0 := by
      have h1 := congrArg stN hmem
      rw [stN.right_inv (Set.mem_univ y), hstN_S] at h1
      exact h1
    exact hy hy0
  let diff : (ℝ ∙ v)ᗮ → ℝ := fun y => (gN y - gS (stS (stN.symm y))) / (2 * Real.pi)
  have hdiff_cont : ContinuousOn diff W := by
    have h1 : ContinuousOn (fun y => stS (stN.symm y)) W :=
      stS.continuousOn.comp hstN_cont_symm.continuousOn hW_sub
    exact ((gN.continuous.continuousOn.sub (gS.continuous.comp_continuousOn h1)).div_const _)
  have hdiff_int : ∀ y ∈ W, ∃ k : ℤ, diff y = k := by
    intro y hy
    have h1 : Circle.exp (gN y) = f (stN.symm y) := congrFun hgN y
    have h2 : Circle.exp (gS (stS (stN.symm y))) = f (stN.symm y) := by
      have := congrFun hgS (stS (stN.symm y))
      dsimp at this
      rw [stS.left_inv (hW_sub y hy)] at this
      exact this
    obtain ⟨k, hk⟩ := (circle_exp_eq_iff _ _).1 (h1.trans h2.symm)
    exact ⟨k, by dsimp [diff]; rw [hk, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']⟩
  have hrank : 1 < Module.rank ℝ (ℝ ∙ v)ᗮ := by
    have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
      have hline : Module.finrank ℝ (ℝ ∙ v) = 1 := finrank_span_singleton (by intro h; simp [h] at hv)
      omega
    rw [← Module.finrank_eq_rank, hfin]
    norm_num
  have hW_conn : IsConnected W := isConnected_compl_singleton_of_one_lt_rank hrank 0
  obtain ⟨y₀, hy₀⟩ := hW_conn.nonempty
  obtain ⟨k₀, hk₀⟩ := hdiff_int y₀ hy₀
  have hdiff_const : ∀ y ∈ W, diff y = k₀ := by
    intro y hy
    have himg : IsPreconnected (diff '' W) := hW_conn.isPreconnected.image diff hdiff_cont
    have hclopen : ∀ z ∈ diff '' W, z = (k₀ : ℝ) := by
      have hsub : diff '' W ⊆ Set.range ((↑) : ℤ → ℝ) := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨k, hk⟩ := hdiff_int w hw
        exact ⟨k, hk.symm⟩
      have hU : IsOpen (Metric.ball (k₀ : ℝ) (1 / 2)) := Metric.isOpen_ball
      have hV : IsOpen (Metric.closedBall (k₀ : ℝ) (1 / 2))ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hcov : diff '' W ⊆ Metric.ball (k₀ : ℝ) (1 / 2) ∪ (Metric.closedBall (k₀ : ℝ) (1 / 2))ᶜ := by
        rintro z hz
        obtain ⟨k, rfl⟩ := hsub hz
        by_cases hk : k = k₀
        · left; subst hk; simp [Metric.mem_ball]
        · right
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, not_le]
          have hne : |(k : ℝ) - (k₀ : ℝ)| ≥ 1 := by
            have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.2 hk)
            exact_mod_cast this
          linarith
      have hne_inter : (diff '' W ∩ Metric.ball (k₀ : ℝ) (1 / 2)).Nonempty :=
        ⟨k₀, ⟨y₀, hy₀, hk₀⟩, by simp [Metric.mem_ball]⟩
      have hdisj : Disjoint (Metric.ball (k₀ : ℝ) (1 / 2)) (Metric.closedBall (k₀ : ℝ) (1 / 2))ᶜ := by
        rw [Set.disjoint_compl_right_iff_subset]
        exact Metric.ball_subset_closedBall
      have hsub_ball : diff '' W ⊆ Metric.ball (k₀ : ℝ) (1 / 2) := by
        by_contra hnot
        have hne2 : (diff '' W ∩ (Metric.closedBall (k₀ : ℝ) (1 / 2))ᶜ).Nonempty := by
          obtain ⟨z, hz, hnb⟩ := Set.not_subset.1 hnot
          exact ⟨z, hz, (hcov hz).resolve_left hnb⟩
        obtain ⟨z, hz, h1, h2⟩ := himg _ _ hU hV hcov hne_inter hne2
        exact Set.disjoint_left.1 hdisj h1 h2
      intro z hz
      obtain ⟨k, rfl⟩ := hsub hz
      have hb : |(k : ℝ) - (k₀ : ℝ)| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hsub_ball hz
      by_contra hne
      have hge : (1 : ℝ) ≤ |(k : ℝ) - (k₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |k - k₀| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne))
        exact_mod_cast this
      linarith
    exact hclopen (diff y) ⟨y, hy, rfl⟩
  let raw : S2 → ℝ := fun x => if x = pN then gS (stS x) + k₀ * (2 * Real.pi) else gN (stN x)
  have hraw_on_N : ∀ x ∈ stN.source, raw x = gN (stN x) := by
    intro x hx
    have hne : x ≠ pN := by simpa [stN, pN] using hx
    simp [raw, hne]
  have hraw_on_S : ∀ x ∈ stS.source, raw x = gS (stS x) + k₀ * (2 * Real.pi) := by
    intro x hx
    by_cases hxn : x = pN
    · simp [raw, hxn]
    · simp only [raw, hxn, ↓reduceIte]
      have hxN : x ∈ stN.source := by simpa [stN, pN] using hxn
      have hyW : stN x ∈ W := by
        intro h0
        have hxs : x = pS := by
          have := congrArg stN.symm h0
          rw [stN.left_inv hxN, hstN_symm0] at this
          exact this
        exact (by simpa [stS, pS] using hx : x ≠ pS) hxs
      have hd := hdiff_const (stN x) hyW
      dsimp [diff] at hd
      rw [stN.left_inv hxN, div_eq_iff Real.two_pi_pos.ne'] at hd
      linarith
  have hraw_cont : Continuous raw := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxn : x = pN
    · have hxS : x ∈ stS.source := by subst hxn; simpa [stS, pS] using hpNS
      have hcontS : ContinuousOn (fun z => gS (stS z) + k₀ * (2 * Real.pi)) stS.source :=
        (gS.continuous.comp_continuousOn stS.continuousOn).add continuousOn_const
      exact (hcontS.continuousAt (stS.open_source.mem_nhds hxS)).congr
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨stS.source, stS.open_source.mem_nhds hxS,
          fun z hz => (hraw_on_S z hz).symm⟩)
    · have hxN : x ∈ stN.source := by simpa [stN, pN] using hxn
      have hcontN : ContinuousOn (fun z => gN (stN z)) stN.source :=
        gN.continuous.comp_continuousOn stN.continuousOn
      exact (hcontN.continuousAt (stN.open_source.mem_nhds hxN)).congr
        (Filter.eventuallyEq_iff_exists_mem.2 ⟨stN.source, stN.open_source.mem_nhds hxN,
          fun z hz => (hraw_on_N z hz).symm⟩)
  refine ⟨⟨fun x => raw x / (2 * Real.pi), hraw_cont.div_const _⟩, fun x => ?_⟩
  change f x = Circle.exp (2 * Real.pi * (raw x / (2 * Real.pi)))
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  by_cases hxn : x = pN
  · have hxS : x ∈ stS.source := by subst hxn; simpa [stS, pS] using hpNS
    rw [hraw_on_S x hxS, Circle.exp_add]
    have hexp_k : Circle.exp ((k₀ : ℝ) * (2 * Real.pi)) = 1 := by
      apply Subtype.ext
      change Complex.exp (((k₀ : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1
      rw [Complex.exp_eq_one_iff]
      exact ⟨k₀, by push_cast; ring⟩
    rw [hexp_k, mul_one]
    have h := congrFun hgS (stS x)
    dsimp at h
    rw [stS.left_inv hxS] at h
    exact h.symm
  · have hxN : x ∈ stN.source := by simpa [stN, pN] using hxn
    rw [hraw_on_N x hxN]
    have h := congrFun hgN (stN x)
    dsimp at h
    rw [stN.left_inv hxN] at h
    exact h.symm

end BioProblems.Proofs.SpherePhaseLift
