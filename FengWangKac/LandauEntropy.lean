import FengWangKac.LandauEntropyFlux
import FengWangKac.ClassicalEstimates

/-!
# The relative entropy identity for a classical Landau solution

The flux equation gives the scalar derivative at each velocity. The
quadratic logarithm bound and the Gaussian decay of the physical flux
justify differentiation under the integral at every positive time.
Spatial integration by parts identifies the derivative with the
negative pair dissipation used in Lemma 6.2.
-/

noncomputable section
open MeasureTheory Real Metric Filter
open scoped Topology

namespace FengWangKac

variable {u : ℝ → Velocity → ℝ} {t G H l L : ℝ}

theorem LandauFluxEquationAt.entropy_derivative (he : LandauFluxEquationAt u t)
    (hp : ∀ v, 0 < u t v) (v : Velocity) :
    HasDerivAt (fun s => u s v * log (u s v / maxwellian v))
      (landauEntropyRate (u t) v) t := by
  have hv := hp v
  have hm := maxwellian_pos v
  have h : HasDerivAt (fun s => u s v) (velocityDivergence (landauMassFlux (u t)) v) t := he v
  have hd := h.mul ((h.div_const (maxwellian v)).log (div_pos hv hm).ne')
  convert hd using 1
  unfold landauEntropyRate landauEntropyVariable
  field_simp
  ring

/-- Entropy dissipation from the divergence equation and spatial estimates
alone. The bounds on the logarithmic derivatives are uniform in time. -/
theorem landau_entropy_identity (hl : 0 < l) (hL : 0 < L)
    (hf : ∀ t, 0 < t → GaussianProfile l L (u t))
    (hd : ∀ t, 0 < t → Differentiable ℝ (u t))
    (hb : ∀ t, 0 < t → FluxBounds (u t) G H)
    (he : ∀ t, 0 < t → LandauFluxEquationAt u t) : LandauEntropyIdentity u := by
  intro t ht
  let F (s : ℝ) (v : Velocity) := u s v * log (u s v / maxwellian v)
  let F' (s : ℝ) := landauEntropyRate (u s)
  have hM := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have hm (s : ℝ) (hs : 0 < s) : AEStronglyMeasurable (F s) volume := by
    have hu := (hf s hs).integrable.aemeasurable
    exact (hu.mul (hu.div hM.aemeasurable).log).aestronglyMeasurable
  obtain ⟨B,hB,hb'⟩ := equilibrium_entropy_majorant hl hL
  have hi : Integrable (F t) := hB.mono' (hm t ht) (by
    simpa only [F, Real.norm_eq_abs] using hb' _ (hf t ht))
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    linarith
  obtain ⟨id,ir,hr⟩ := (hb t ht).landau_entropy_ibp (hf t ht) hl hL (hd t ht)
  have henv := integrable_entropyEnvelope ((hf t ht).fluxWeight hl hL).pos
    (landauEntropyVariableBound l L) (3 * massFluxScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  have hd' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := t) ht
    (by filter_upwards [lt_mem_nhds ht] with s hs; exact hm s hs) hi ir.aestronglyMeasurable
    (ae_of_all _ fun v s hs => (hb s (ht' s hs)).entropyRate_bound
      ((hf s (ht' s hs)).fluxWeight hl hL) (hf s (ht' s hs)) hl hL (hd s (ht' s hs)) v)
    henv (ae_of_all _ fun v s hs => (he s (ht' s hs)).entropy_derivative (hf s (ht' s hs)).pos v)
  refine ⟨id, ?_⟩
  rw [← hr]
  exact hd'.2

/-- The one-particle inputs for the finite-time theorem already imply
the entropy identity required by the uniform-in-time argument. -/
theorem ClassicalInputs.entropy_identity {a : InitialBounds} {b : LandauBounds}
    (h : ClassicalInputs a b u) : LandauEntropyIdentity u := by
  obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
  exact landau_entropy_identity hl hL (fun t ht => hp u h t ht.le)
    (fun t ht => (h.space t ht).differentiable (by norm_num)) h.flux h.divergence

end FengWangKac
