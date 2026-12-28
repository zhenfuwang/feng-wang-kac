import FengWangKac.SharpSliceShift
import FengWangKac.SharpPowerData

/-! # Recovering a classical reference by shifting the time origin -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

variable {l U G H d : ℝ}

theorem translated_reference (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ G > (0 : ℝ), ∃ H > (0 : ℝ),
    ∀ u, IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      ∀ d, 0 < d → ClassicalData L J K (u d) → Reference l U G H (fun t => u (t+d)) := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := data_reference hL hJ K
  refine ⟨l,hl,U,hU,G,hG,H,hH,?_⟩
  intro u h hs hn d hd hi
  obtain ⟨a,h₀,h₁,h₂,ha⟩ := hi.initial hL hJ hK
  let v := fun t => u (t+d)
  have hg : InitialDensity a (v 0) := by simpa only [v,zero_add] using ha
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Velocity => (z.1+d,z.2)) := by fun_prop
  have hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Ioi 0 ×ˢ univ) :=
    hs.comp hc.contDiffOn fun _ hz => ⟨add_pos hz.1 hd,hz.2⟩
  have hb : LocallyBoundedLandau v := by
    intro R hR
    obtain ⟨C,hC⟩ := hn (R+d) (add_pos hR hd)
    exact ⟨C,fun t ht htR => hC _ (add_pos ht hd) (add_le_add_right htR _)⟩
  have he : IsLandauSolution v := by
    refine IsLandauSolution.of_local_norms (fun t ht => h.nonneg _ (add_nonneg ht hd.le))
      (h.continuous.comp hc.continuous.continuousOn fun _ hz =>
        ⟨add_nonneg hz.1 hd.le,hz.2⟩) hv hb ?_
    intro t ht x
    exact (deriv_comp_add_const (fun s => u s x) d t).trans (h.equation _ (add_pos ht hd) x)
  obtain ⟨σ,hσ⟩ := he.exists_frame
  exact hr h₀ h₁ h₂ v (hσ.upper_trace hg hv hb)

theorem unshift (h : Reference l U G H (fun t => u (t+d))) (ht : d < t) :
    Slice l U G H (u t) ∧ LandauFluxEquationAt u t := by
  have hp : 0 < t + -d := by linarith
  refine ⟨by simpa using h.slice _ hp,?_⟩
  intro v
  simpa using (h.equation _ hp v).comp_add_const t (-d)

end FengWangKac.Sharp
