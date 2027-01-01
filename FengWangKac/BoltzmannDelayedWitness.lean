import FengWangKac.BoltzmannDelayedLoss

/-! # A nonzero mixture gap arbitrarily soon after a factorized time -/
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
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

open Renewal EntropySupport Continuation.Partial.Smoothing

theorem witness (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hp : CompactChaos.Point (particles hf.slice hb.folded hγ) u s)
    (hT : s < T) (hn : ¬ Factors (particles hf.slice hb.folded hγ) u T) :
    ∃ (I : ℝ) (U : ∀ k, ℝ → Configuration k → ℝ) (B : Mixture b γ f I U),
      mixtureGap B u s = 0 ∧ 0 < mixtureGap B u T := by
  unfold Factors at hn
  push_neg at hn
  obtain ⟨ψ,U,hu,hu'⟩ := hn
  have hz := chain hf.slice hb hν hγ hg hd
  obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
    S.soft S.base (fun _ hc => hc.deFinetti)
  have he : mixtureGap B u s = 0 := by
    apply (B.equivalence hl hs).mpr
    intro k
    exact (hu.tensor_of_point hz hs (version_density hl hs)
      ((CompactChaos.point_ae hl hs).mp hp)
      (fun _ hn => CompactChaos.finite hl hf hb.folded hγ hn hs) k).trans
        (tensor_ae (version_eq hl hs) _)
  have h₀ := hs.trans hT.le
  refine ⟨_,_,B,he,lt_of_le_of_ne (B.gap_range hl h₀).1 ?_⟩
  exact fun h => hu' (B.factor hl h₀ h.symm 2)

theorem branch (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ t > s, ∃ T ∈ Ioo s t,
        ∃ (I : ℝ) (U : ∀ k, ℝ → Configuration k → ℝ) (B : Mixture b γ f I U),
          mixtureGap B u s = 0 ∧ 0 < mixtureGap B u T := by
  obtain ⟨s,hs,hp,hh⟩ := first_loss hl hf hb hν hγ hg hd hn
  have h₀ := hp s (right_mem_Icc.mpr hs.le)
  refine ⟨s,⟨hs,?_⟩,hp,fun t ht => ?_⟩
  · intro h
    obtain ⟨t,ht,hc⟩ := Spatial.local_control hl hb hν hs h
    obtain ⟨T,hT,he⟩ := hh (t-s) (sub_pos.mpr ht)
    exact he (factors_after hl hf hb hν hγ hg hd hs.le h₀
      (le_add_of_nonneg_right hT.1.le)
      (hc.restrict (Ioc_subset_Ioc_right (show s+T ≤ t by linarith only [hT.2]))))
  obtain ⟨T,hT,he⟩ := hh (t-s) (sub_pos.mpr ht)
  have hh' := lt_add_of_pos_right s hT.1
  exact ⟨s+T,⟨hh',by linarith only [hT.2]⟩,witness hl hf hb hν hγ hg hd hs.le h₀ hh' he⟩

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
