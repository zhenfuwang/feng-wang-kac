import FengWangKac.KacProcessMartingale

/-! # The same martingale identity with the antisymmetric particle diffusion -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}

theorem Balance.congr {u v u' v' : Ω → ℝ} {d e : ℝ → Ω → ℝ} (h : Balance Q s t u v d)
    (hst : s ≤ t) (hu : u =ᵐ[Q] u') (hv : v =ᵐ[Q] v')
    (he : ∀ r ∈ Icc s t, d r =ᵐ[Q] e r) : Balance Q s t u' v' e := by
  have hx : (fun r => ∫ x, d r x ∂Q) =ᵐ[volume.restrict (uIoc s t)] (fun r => ∫ x, e r x ∂Q) := by
    rw [uIoc_of_le hst]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using
      integral_congr_ae (he r (Ioc_subset_Icc_self hr))
  refine ⟨h.initial.congr hu,h.final.congr hv,fun r hr => (h.rate r hr).congr (he r hr),
    h.time.congr_ae hx,?_⟩
  rw [← integral_congr_ae hu,← integral_congr_ae hv,← intervalIntegral.integral_congr_ae_restrict hx]
  exact h.eq

theorem Realization.diffusion (h : Realization (propagator W hn) μ Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (hH : Measurable[past X s] H) (hb : ∀ x, |H x| ≤ B)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Balance Q s t (fun x => φ (X s x) * H x) (fun x => φ (X t x) * H x)
      (fun r x => KacDiffusion.generator φ (X r x) * H x) := by
  refine (h.martingale hs hst hH hb hc hk).congr hst EventuallyEq.rfl EventuallyEq.rfl ?_
  intro r hr
  filter_upwards [h.agree (hs.trans hr.1) (KacDiffusion.generator_eq_ae hc)] with x hx
  exact congrArg (· * H x) hx.symm

end FengWangKac.KacProcess
