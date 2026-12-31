import FengWangKac.BoltzmannHSLwsTensor

/-! # Unique time traces on each level of the hierarchy -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation Continuation.PairLimit Continuation.Viscosity
variable {u₁ : ℝ → Velocity → ℝ} {f₁ : Velocity → ℝ}
variable {P₁ : Scheme b γ f₀} {ρ : ℕ → ℕ}

open Partial.Smoothing

variable {U₁ : ∀ k, ℝ → Configuration k → ℝ}

theorem Hierarchy.time (hu : Hierarchy b γ f₀ I U) (hb : First b) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    ‖expect (U k t) P₀ - expect (U k s) P₀‖ ≤ k * price b L I * (t-s) := by
  rw [(hu.equation hs ht hr hl hM).2,← abs_of_nonneg (sub_nonneg.mpr ht)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr' => ?_
  have h₀ : 0 ≤ r := hs.trans ((uIoc_of_le ht ▸ hr' : r ∈ Ioc s t).1.le)
  exact external_bound (hu.law _ r h₀) hb hγ hl

theorem Hierarchy.smooth_time (hu : Hierarchy b γ f₀ I U) (hb : First b) (hγ : VerySoft γ)
    (hs : 0 ≤ s) (ht : s ≤ t) {m : ℕ} (h : TestBound (particleBump (N := k) m) L)
    (W : Configuration k) :
    ‖particleMollify m (U k t) W - particleMollify m (U k s) W‖ ≤
      k * price b L I * (t-s) :=
  hu.time hb hγ hs ht (h.smooth.comp (contDiff_const.sub contDiff_id))
    (kernel_lip (lip_of_test h) W) (fun _ => h.value _)

theorem Hierarchy.unique_trace (hu : Hierarchy b γ f₀ I U) (hv : Hierarchy b γ f₀ I U₁)
    (hb : First b) (hγ : VerySoft γ)
    (he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), U k t =ᵐ[volume] U₁ k t)
    (ht : 0 ≤ t) : U k t =ᵐ[volume] U₁ k t := by
  have hh (m : ℕ) (W : Configuration k) : particleMollify m (U k t) W =
      particleMollify m (U₁ k t) W := by
    obtain ⟨L,hl⟩ := kernel_cost k m
    let A := k * price b L I
    have hp : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (price_nonneg _ hl.nonneg _)
    rw [← sub_eq_zero,← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
    let δ := ε/(2*A+1)
    have hd : 0 < δ := by unfold δ; positivity
    have hpos : volume (Ioc t (t+δ)) ≠ 0 := by
      rw [Real.volume_Ioc,add_sub_cancel_left]
      exact (ENNReal.ofReal_pos.mpr hd).ne'
    have he' := ae_restrict_of_ae_restrict_of_subset
      (show Ioc t (t+δ) ⊆ Ioi (0:ℝ) from fun _ hs => ht.trans_lt hs.1) he
    obtain ⟨s,hs,hs'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos he'
    have heq : particleMollify m (U k s) W = particleMollify m (U₁ k s) W := by
      refine integral_congr_ae ?_
      filter_upwards [hs'] with V hV
      rw [hV]
    have h₁ := hu.smooth_time hb hγ ht hs.1.le hl W
    have h₂ := hv.smooth_time hb hγ ht hs.1.le hl W
    rw [← heq] at h₂
    refine (norm_sub_le_norm_sub_add_norm_sub _ (particleMollify m (U k s) W) _).trans ?_
    rw [norm_sub_rev (particleMollify m (U k t) W)]
    have h₃ := mul_le_mul_of_nonneg_left (show s-t ≤ δ by linarith [hs.2]) hp
    have h₄ : δ*(2*A+1) = ε := div_mul_cancel₀ _ (by positivity)
    unfold A at *
    linarith only [h₁,h₂,h₃,h₄,hd]
  filter_upwards [particleMollify_ae_tendsto (hu.law k t ht).integrable.locallyIntegrable,
    particleMollify_ae_tendsto (hv.law k t ht).integrable.locallyIntegrable] with W ha hc
  exact tendsto_nhds_unique (ha.congr' (Eventually.of_forall fun m => hh m W)) hc

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
