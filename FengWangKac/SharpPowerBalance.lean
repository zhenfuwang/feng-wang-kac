import FengWangKac.SharpPowerLog
import FengWangKac.SharpPowerRate

/-!
# From the power balance to the logarithmic power identity

The unnormalized balance involves only integrals on an energy sublevel.
Use the positive lower bound on truncated power moments to divide both
the evolution and the dissipation by their normalizing factor.
-/

noncomputable section
open Real Set MeasureTheory

namespace FengWangKac.Sharp

variable {N : ℕ} {l L C K B T : ℝ}
  {P G w : ℝ → Configuration N → ℝ} {A U : ℝ → Configuration N → Configuration N}

structure PowerBalance (P G : ℝ → Configuration N → ℝ)
    (A U : ℝ → Configuration N → Configuration N) (w : ℝ → Configuration N → ℝ)
    (B p₀ T : ℝ) : Prop where
  spatial : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ p ∈ Ioc 1 p₀,
    IntegrableOn (fun V => collisionForm V (p • A t V) * powerDensity (P t) (G t) p V)
      (lowEnergy B N) ∧
    IntegrableOn (fun V => powerDefect (A t) (U t) (w t) p V * powerDensity (P t) (G t) p V)
      (lowEnergy B N)
  balance : ∀ p v : ℝ → ℝ, (∀ t ∈ Icc 0 T, p t ∈ Ioc 1 p₀) →
    (∀ t ∈ Icc 0 T, HasDerivAt p (v t) t) → ContinuousOn v (Icc 0 T) →
    let j := fun t => ∫ V in lowEnergy B N,
      collisionForm V (p t • A t V) * powerDensity (P t) (G t) (p t) V
    let g := fun t => ∫ V in lowEnergy B N, powerRateDensity (P t) (G t)
      (A t) (U t) (w t) (p t) (v t) V
    IntervalIntegrable g volume 0 T ∧ IntervalIntegrable j volume 0 T ∧
      ∀ t ∈ Icc 0 T, truncatedPower (P t) (G t) B (p t) =
        truncatedPower (P 0) (G 0) B (p 0) + ∫ s in (0:ℝ)..t, g s

theorem PowerBalance.chainRule (h : PowerBalance P G A U w B (powerMax l L) T)
    (hf : PowerProfiles P G l L T) (hl : 0 < l) (hL : 0 < L) (hT : 0 ≤ T)
    (hn : 0 < N) (hb : powerThreshold l L ≤ B) :
    PowerChainRule P G A B (powerMax l L) T
      (fun t => tiltDefect (P t) (G t) (A t) (U t) (w t) B) := by
  constructor
  · intro p hp
    filter_upwards [h.spatial] with t ht
    exact tilt_integrable_of_local (P t) (G t) B p
      (X := fun V => collisionForm V (p • A t V)) (ht p hp).1
  intro p v hp hv hcv
  let Z := fun s => truncatedPower (P s) (G s) B (p s)
  let g := fun s => ∫ V in lowEnergy B N, powerRateDensity (P s) (G s)
    (A s) (U s) (w s) (p s) (v s) V
  let j := fun s => tiltCost (P s) (G s) (A s) B (p s)
  let r := fun s => powerRate (p s) (v s) (tiltSlope (P s) (G s) B (p s)) (j s)
    (tiltDefect (P s) (G s) (A s) (U s) (w s) B (p s))
  have hz (s) (hs : s ∈ Icc 0 T) : 0 < Z s :=
    hf.positive hl hL hn hb hs (Ioc_subset_Icc_self (hp _ hs))
  obtain ⟨hg,hj,he⟩ := h.balance p v hp hv hcv
  have hc := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le hT] at hc
  have hcont : ContinuousOn Z (Icc 0 T) := (continuousOn_const.add hc).congr he
  have hi : ContinuousOn (fun s => (Z s)⁻¹) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact hcont.inv₀ (fun s hs => (hz s hs).ne')
  have hj' : IntervalIntegrable j volume 0 T := by
    apply (hj.continuousOn_mul hi).congr
    intro s _
    exact (tilt_integral _ _ _ _ (fun V => collisionForm V (p s • A s V))).symm
  have hr : (fun s => (Z s)⁻¹ * g s) =ᵐ[volume.restrict (Ioc 0 T)] r := by
    filter_upwards [h.spatial,ae_restrict_mem measurableSet_Ioc] with s hs ht
    have ht' := Ioc_subset_Icc_self ht
    obtain ⟨h₁,h₂⟩ := hs _ (hp _ ht')
    exact (hf.envelope s ht').tilt_power_rate (hf.reference s ht') hl hL (hz s ht')
      (A := A s) (U := U s) (w := w s)
      (tilt_integrable_of_local _ _ _ _ (X := fun V => collisionForm V (p s • A s V)) h₁)
      (tilt_integrable_of_local _ _ _ _ (X := powerDefect (A s) (U s) (w s) (p s)) h₂) _
  obtain ⟨hir,hlg⟩ := log_integral_chain hT hg hz he
  refine ⟨hir.congr_ae (by rwa [uIoc_of_le hT]),hj',?_⟩
  intro t ht
  refine (hlg t ht).trans (congrArg (fun x => log (Z 0) + x) ?_)
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl ht.2) hr

end FengWangKac.Sharp
