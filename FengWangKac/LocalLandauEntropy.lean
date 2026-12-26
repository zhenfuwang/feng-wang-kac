import FengWangKac.LocalLandauBasic

/-!
# Entropy balance on each compact time interval

Continuity at zero uses a finite-time profile. At a positive time t the
same spatial majorant works for every time strictly between zero and 2t,
which permits differentiation under the integral.
-/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology

namespace FengWangKac.LocalLandauInputs

variable {u : ℝ → Velocity → ℝ} {a : InitialBounds}

theorem entropy_continuous (h : LocalLandauInputs a u) :
    ContinuousOn (fun t => velocityEntropy (u t) maxwellian) (Ici 0) := by
  intro t ht
  have ht₀ : 0 ≤ t := ht
  let T := t + 1
  have hT : 0 < T := by unfold T; linarith
  have htT : t < T := by unfold T; linarith
  obtain ⟨l,hl,L,hL,_,_,hp,_⟩ := h.profile T hT
  let v := fun s => u (min s T)
  have hg (s : ℝ) (hs : 0 ≤ s) : GaussianProfile l L (v s) :=
    hp _ (le_min hs hT.le) (min_le_right _ _)
  have hc (x : Velocity) : ContinuousOn (fun s => v s x) (Ici 0) :=
    (h.time_continuous x).comp (continuous_id.min continuous_const).continuousOn
      (fun _ hs => le_min hs hT.le)
  have he := continuousOn_velocityEntropy hl hL hg (ae_of_all _ hc)
  refine (he t ht).congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htT)] with s hs
  simp only [v, min_eq_left hs.le]

theorem entropy_integrable (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => u t v * log (u t v / maxwellian v)) := by
  obtain ⟨l,hl,L,hL,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  have hg := hp t ht (by linarith)
  obtain ⟨B,hB,hb⟩ := equilibrium_entropy_majorant hl hL
  have hm := Integrable.of_integral_ne_zero (integral_maxwellian.trans_ne one_ne_zero)
  have hu := hg.integrable.aemeasurable
  refine hB.mono' (hu.mul (hu.div hm.aemeasurable).log).aestronglyMeasurable ?_
  simpa only [Real.norm_eq_abs] using hb _ hg

theorem entropy_identity (h : LocalLandauInputs a u) : LandauEntropyIdentity u := by
  intro t ht
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  obtain ⟨id,ir,hr⟩ := hf.landau_entropy_ibp hp hl hL hd
  let F (s : ℝ) (v : Velocity) := u s v * log (u s v / maxwellian v)
  let F' (s : ℝ) := landauEntropyRate (u s)
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (h.entropy_integrable s hs.le).aestronglyMeasurable
  have henv := integrable_entropyEnvelope (hp.fluxWeight hl hL).pos
    (landauEntropyVariableBound l L) (3 * massFluxScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    linarith
  have hd' := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := t) ht hmeas
    (h.entropy_integrable t ht.le) ir.aestronglyMeasurable
    (ae_of_all _ fun v s hs => (hb s hs).2.1.entropyRate_bound
      ((hb s hs).1.fluxWeight hl hL) (hb s hs).1 hl hL (hb s hs).2.2 v)
    henv (ae_of_all _ fun v s hs => (h.divergence s (ht' s hs)).entropy_derivative
      (hb s hs).1.pos v)
  refine ⟨id, ?_⟩
  rw [← hr]
  exact hd'.2

end FengWangKac.LocalLandauInputs
