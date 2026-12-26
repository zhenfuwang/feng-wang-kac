import FengWangKac.SmoothParticleLimit
import FengWangKac.SmoothParticleComparison

/-!
# Passing the logarithmic test through the two spatial limits

For fixed positive time, every strict lower bound for the desired
rate holds eventually for the smooth localized probability. The proof
uses only integrability of the logarithmic test coefficient on the
chosen energy sublevel.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.SmoothParticle

variable {N : ℕ} {F : ℝ → Configuration N → ℝ} {s G H K l L C c R A : ℝ}
  {ψ : ℝ → ℝ} {f : Velocity → ℝ}

theorem Estimate.tested (h : Estimate G H K l L C c) (hn : 0 < N)
    (hf : GaussianProfile l L f) (hreg : ContDiff ℝ (1 + 1) f) (hfl : FluxBounds f G H)
    (hc : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Icc 0 1)
    (hs : Function.support (ψ ∘ energy (N := N)) ⊆ lowEnergy K N)
    (hl : IntegrableOn (logTestDensity f (fun _ => 1)) (lowEnergy K N))
    (hi : Integrable (F s)) (hu : ∀ᵐ V ∂volume, F s V ∈ Icc 0 A)
    (hp : ∀ n V, 0 < roundMollify n (F s) V)
    (hm : 0 < mass (ψ ∘ energy) (F s)) (hR : 0 < R) :
    IteratedIntegral.Tested (cost F ψ) (error N ψ) s (demand f C c R (ψ ∘ energy) (F s)) := by
  obtain ⟨h₁,h₂⟩ := demand_limits C c R hc hb hs hf.pos hreg.continuous hl hi hu hm
  intro δ hδ
  refine ⟨(4 / δ + 4) * A,?_⟩
  intro y hy
  filter_upwards [h₁.eventually (lt_mem_nhds hy),h₂] with m hm' h₂'
  filter_upwards [h₂'.1.eventually (lt_mem_nhds hm'),h₂'.2] with n hn' hpos
  have hb' (V) : roundMollify n (F s) V ≤ A :=
    (roundMollify_bounds hi (V := V) (hu.mono fun _ hv _ => hv) n).2
  exact hn'.le.trans (h hn hf hreg hfl hc hk hb hs
    (roundMollify_smooth hi.locallyIntegrable n) (hp n) hb' m hpos R hR δ hδ)

end FengWangKac.SmoothParticle
