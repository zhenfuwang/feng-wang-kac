import FengWangKac.BoltzmannHSUaqAction
import FengWangKac.BoltzmannHSLwuDefs

/-! # Time modulus of hierarchy observables and particle mollifications -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
theorem hier_time (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    ‖expect (U₀ k t) P₀ - expect (U₀ k s) P₀‖ ≤
      k * Marginal.price b L I * |t-s| := by
  have aux {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
      ‖expect (U₀ k t) P₀ - expect (U₀ k s) P₀‖ ≤
        k * Marginal.price b L I * |t-s| := by
    rw [(hu.equation hs ht hr hl hM).2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr' => ?_
    have h₀ : 0 ≤ r := hs.trans ((uIoc_of_le ht ▸ hr' : r ∈ Ioc s t).1.le)
    exact external_bound (hu.law _ r h₀) hb hγ hl
  rcases le_total s t with h|h
  · exact aux hs h
  rw [norm_sub_rev,abs_sub_comm]
  exact aux ht h

theorem mollified_time (hu : Hierarchy b γ f I U₀) (hb : First b) (hγ : VerySoft γ)
    (hs : ∀ i, 0 ≤ r₁ i) (ht : 0 ≤ t) (hl : Tendsto r₁ atTop (𝓝 t))
    (m : ℕ) (V : Configuration k) :
    Tendsto (fun i => particleMollify m (U₀ k (r₁ i)) V) atTop
      (𝓝 (particleMollify m (U₀ k t) V)) := by
  obtain ⟨L,h⟩ := kernel_cost k m
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun i => hier_time hu hb hγ ht (hs i) (h.smooth.comp (contDiff_const.sub contDiff_id))
      (ParticleFI.Marginal.kernel_lip (lip_of_test h) V) (fun _ => h.value _)) ?_
  simpa only [sub_self,abs_zero,mul_zero] using (hl.sub_const t).abs.const_mul
    ((k:ℝ) * Marginal.price b L I)

theorem mollified_nn (hf : FisherLaw P₀ I) (m : ℕ) (V : Configuration k) :
    0 ≤ particleMollify m P₀ V := by
  apply integral_nonneg_of_ae
  filter_upwards [hf.nonneg] with W hW
  exact mul_nonneg (particleBump_nonneg _ _) hW

theorem mollified_mass (hf : FisherLaw P₀ I) (m : ℕ) :
    (∫ V, particleMollify m P₀ V) = 1 :=
  (particleMollify_integral hf.integrable m).trans hf.mass

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
