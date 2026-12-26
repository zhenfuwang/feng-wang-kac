import FengWangKac.LandauMassFlux
import FengWangKac.BarrierLandau
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Mass conservation for the classical one-particle solution

The Gaussian upper bound controls the time derivative through the physical
flux. The integral is differentiable at every positive time with derivative
zero. Continuity up to time zero recovers the initial mass.
-/

noncomputable section
open MeasureTheory Real Metric Filter Set
open scoped Topology

namespace FengWangKac

variable {u : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame} {A α G H : ℝ}

/-- Constancy on the closed half-line from the derivative on the open half-line. -/
private theorem mass_constant {m : ℝ → ℝ} (hm : ContinuousOn m (Ici 0))
    (hd : ∀ t, 0 < t → HasDerivAt m 0 t) (t : ℝ) (ht : 0 ≤ t) : m t = m 0 := by
  have hd' : ∀ t ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt m 0 (interior (Ici 0)) t :=
    fun t h => (hd t (by rwa [interior_Ici] at h)).hasDerivWithinAt
  have hp := monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun _ => 0) (convex_Ici _)
    hm hd' (fun _ _ => le_rfl)
  have hn := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun _ => 0) (convex_Ici _)
    hm hd' (fun _ _ => le_rfl)
  exact le_antisymm (hn left_mem_Ici ht ht) (hp left_mem_Ici ht ht)

/-- Conservation for any initial mass. The space-time continuity and
nonnegativity hypotheses are needed only on the closed time half-line. -/
theorem IsClassicalLandauSolution.mass_eq_initial (h : IsClassicalLandauSolution u σ)
    (hA : 0 < A) (hα : 0 < α)
    (hg : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) :
    ∀ t, 0 ≤ t → (∫ v, u t v) = ∫ v, u 0 v := by
  have hc (t : ℝ) (ht : 0 ≤ t) : Continuous (u t) := by
    apply continuousOn_univ.mp
    exact h.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ v ∂volume, ‖u t v‖ ≤ A * exp (-α * ‖v‖ ^ 2) := by
    filter_upwards [hg t ht] with v hv
    rwa [Real.norm_of_nonneg (h.nonneg t ht v)]
  have hi := (gaussian_integrable_velocity hα).const_mul A
  have htcont : ContinuousOn (fun t => ∫ v, u t v) (Ici 0) := by
    refine continuousOn_of_dominated (F := u)
      (fun t ht => (hc t ht).aestronglyMeasurable) hnorm hi ?_
    filter_upwards with v
    exact h.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
  let a := 2 * (α / 3)
  let K := A * exp (α / 3) / (α / 3)
  have ha : 0 < a := by unfold a; positivity
  have hw (t : ℝ) (ht : 0 < t) : FluxWeight (u t) K a := by
    refine FluxWeight.of_gaussian (hc t ht.le).aestronglyMeasurable hA.le
      (by positivity : 0 < α / 3) ?_
    rw [show 3 * (α / 3) = α by ring]
    exact hnorm t ht.le
  have hd (t : ℝ) (ht : 0 < t) : Differentiable ℝ (u t) :=
    (h.space t ht).differentiable (by norm_num)
  let F' (t : ℝ) := velocityDivergence (landauMassFlux (u t))
  have hbound (t : ℝ) (ht : 0 < t) (v : Velocity) :
      ‖F' t v‖ ≤ 3 * massFluxScale G H K a * exp (-a * ‖v‖ ^ 2) := by
    rw [Real.norm_eq_abs, mul_assoc]
    exact (velocityDivergence_le ((hb t ht).massFlux_diff (hw t ht) (hd t ht) v)).trans
      (mul_le_mul_of_nonneg_left ((hb t ht).massFlux_derivative_bound
        (hw t ht) (hd t ht) (hp t ht) v) (by norm_num))
  apply mass_constant htcont
  intro t ht
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    linarith
  obtain ⟨iF, hz⟩ := (hb t ht).massFlux_integral (hw t ht) (hd t ht) (hp t ht)
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := u) (F' := F') (x₀ := t) ht
    (by filter_upwards [lt_mem_nhds ht] with s hs; exact (hc s hs.le).aestronglyMeasurable)
    (hi.mono' (hc t ht.le).aestronglyMeasurable (hnorm t ht.le)) iF.aestronglyMeasurable
    (ae_of_all _ fun v s hs => hbound s (ht' s hs) v)
    ((gaussian_integrable_velocity ha).const_mul (3 * massFluxScale G H K a))
    (ae_of_all _ fun v s hs => he s (ht' s hs) v)
  have hz' : (∫ v, F' t v) = 0 := hz
  exact hz' ▸ hh.2

/-- One-particle mass conservation, without a mass assumption at positive times. -/
theorem landau_mass_conservation (hA : 0 < A) (hα : 0 < α) (hm : (∫ v, u 0 v) = 1)
    (h : IsClassicalLandauSolution u σ)
    (hg : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (he : ∀ t, 0 < t → LandauFluxEquationAt u t)
    (hp : ∀ t, 0 < t → ∀ v, 0 < u t v)
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H) :
    ∀ t, 0 ≤ t → (∫ v, u t v) = 1 :=
  fun t ht => (h.mass_eq_initial hA hα hg he hp hb t ht).trans hm

end FengWangKac
