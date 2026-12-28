import FengWangKac.SharpInitialProfile
import FengWangKac.SharpTailRefined

/-! # All original and smoothed power estimates starting from initial score control -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}

theorem power_data_of_control (a : InitialBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ G > (0 : ℝ), ∃ H > (0 : ℝ),
    ∀ u, InitialControl a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      PowerData l U G H u := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := positive_reference a
  refine ⟨l,hl,U,hU,G,hG,H,hH,?_⟩
  intro u hi h hs hn
  have hd := hr u hi h hs hn
  have ht := fun t ht => (hd t ht).1
  refine ⟨hl,hU,?_,?_,⟨a.L₁,a.gradient_pos.le,hi.gradient_bound⟩,ht,fun t h => (hd t h).2⟩
  · intro t h'
    rcases h'.eq_or_lt with rfl|h'
    · exact initial_profile h ⟨hi.pos,hi.mass⟩ ht
    exact (ht t h').profile
  refine contDiff_one_iff_fderiv.mpr ⟨hi.differentiable,?_⟩
  simpa only [Function.comp_def,gradient,LinearIsometryEquiv.apply_symm_apply] using
    (InnerProductSpace.toDual ℝ Velocity).continuous.comp (InitialBernstein.gradient_continuous hi)

theorem powers_of_control (a : InitialBounds) (hT : 0 ≤ T) :
    ∃ p ∈ Ioo (1:ℝ) 2, ∃ M > (0:ℝ), ∀ u, InitialControl a (u 0) → IsLandauSolution u →
      ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ) → LocallyBoundedLandau u →
      AllPowers u T p M := by
  obtain ⟨l,hl,U,hU,G,hG,H,hH,hr⟩ := power_data_of_control a
  obtain ⟨p,hp,M,hM,h⟩ := all_powers_positive hl hU hG.le hH.le hT
  refine ⟨p,hp,M,hM,?_⟩
  intro u hi hu hs hn
  refine h u (hr u hi hu hs hn) (fun v => ?_) hs
  exact hu.continuous.comp (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    fun t ht => ⟨ht,mem_univ _⟩

end FengWangKac.Sharp
