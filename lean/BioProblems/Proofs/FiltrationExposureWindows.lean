import BioProblems.Statements.FiltrationExposureWindows
open BioProblems.Statements.FiltrationExposureWindows

namespace BioProblems.Proofs.FiltrationExposureWindows

/- PMC8614878 · Eqs 1–8, Table 2, Monte Carlo simulation and Fig 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614878/ -/
theorem solution_balance (d z c auc : ℝ) (hc : 0 < c) (h : z = d - c*auc) :
    auc = (d-z)/c := by apply (eq_div_iff hc.ne').mpr; nlinarith

theorem solution_window (l h c d : ℝ) (hc : 0 < c) :
    l ≤ d/c ∧ d/c ≤ h ↔ reaches l h c d := by
  rw [le_div_iff₀ hc,div_le_iff₀ hc]; rfl

theorem solution_common (l h cmin cmax : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h)
    (hr : cmin ≤ cmax) :
    (∃ d, ∀ c, cmin ≤ c → c ≤ cmax → reaches l h c d) ↔ l*cmax ≤ h*cmin := by
  constructor
  · rintro ⟨d,hd⟩
    exact (hd cmax hr le_rfl).1.trans (hd cmin le_rfl hr).2
  · intro ok
    exact ⟨l*cmax,fun _ lo hi => ⟨mul_le_mul_of_nonneg_left hi hl,
      ok.trans (mul_le_mul_of_nonneg_left lo hh)⟩⟩

theorem solution_sweep {ι : Type} (T : Finset ι) (c : ι → ℝ) (l h d : ℝ)
    (hit : ∃ i ∈ T, reaches l h (c i) d) :
    ∃ j ∈ T, ∀ i ∈ T, reaches l h (c i) d → reaches l h (c i) (l*c j) := by
  classical
  let S := T.filter fun i => reaches l h (c i) d
  obtain ⟨i,hi,hd⟩ := hit
  have hn : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hd⟩⟩
  obtain ⟨j,hj,hm⟩ := S.exists_max_image (fun k => l*c k) hn
  obtain ⟨hjt,hjd⟩ := Finset.mem_filter.mp hj
  exact ⟨j,hjt,fun k hk he =>
    ⟨hm k (Finset.mem_filter.mpr ⟨hk,he⟩),hjd.1.trans he.2⟩⟩

theorem solution_grid {ι : Type} (T : Finset ι) (c : ι → ℝ) (l h : ℝ)
    (G : Finset ℝ) (hn : G.Nonempty) :
    ∃ d ∈ G, ∀ e ∈ G, (T.filter (fun i => l*c i ≤ e ∧ e ≤ h*c i)).card ≤
      (T.filter (fun i => l*c i ≤ d ∧ d ≤ h*c i)).card :=
  G.exists_max_image (fun e => (T.filter (fun i => l*c i ≤ e ∧ e ≤ h*c i)).card) hn

theorem solution_storage (d c z : ℝ) (hc : 0 < c) (hz : 0 < z) :
    (d-z)/c < d/c := (div_lt_div_iff_of_pos_right hc).mpr (by linarith)

end BioProblems.Proofs.FiltrationExposureWindows
