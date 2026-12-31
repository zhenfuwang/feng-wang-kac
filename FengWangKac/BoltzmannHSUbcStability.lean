import FengWangKac.BoltzmannHSUbcGrowth

/-! # Quantitative stability with an integrated mean Fisher loss -/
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

theorem Mixture.subsolution (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (hr : Control b γ u B₂ E₂ s t) :
    Subsolution B₂ (mixtureGap A₀ u)
      (mixtureGap A₀ u s + (∫ r in Ioc s t, E₂ r) * (1+I^2)) s t := by
  have hp : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ B₂ r := hr.row.mono fun _ h => h.1
  have he : ∀ᵐ r ∂volume.restrict (Ioc s t), 0 ≤ E₂ r := hr.row.mono fun _ h => h.2.1
  refine ⟨hr.rate,hp,A₀.gap_mul_int H hs hr.rate,
    fun _ h => (A₀.gap_range H (hs.trans h.1)).1,fun a ha => ?_⟩
  have hsub : Ioc s a ⊆ Ioc s t := Ioc_subset_Ioc_right ha.2
  have hc := hr.restrict hsub
  have ht' := A₀.comparison H hs ha.1 hc
  unfold fixedPrice at ht'
  rw [integral_add (A₀.gap_mul_int H hs hc.rate) (hc.remainder.mul_const _),
    integral_mul_const] at ht'
  have hy := mul_le_mul_of_nonneg_right (segment_mono hr.remainder he hsub)
    (show 0 ≤ 1+I^2 by positivity)
  linarith only [ht',hy]

theorem Mixture.stability (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Control b γ u B₂ E₂ s t)
    (n : ℕ) (hn : (∫ r in Ioc s t, B₂ r) ≤ (n:ℝ)/2) :
    mixtureGap A₀ u t ≤ 2^n *
      (mixtureGap A₀ u s + (∫ r in Ioc s t, E₂ r) * (1+I^2)) :=
  (A₀.subsolution H hs hr).bound ht n hn

theorem Mixture.rigid (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : s ≤ t) (hr : Control b γ u B₂ (fun _ => 0) s t)
    (hz : mixtureGap A₀ u s = 0) : mixtureGap A₀ u t = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*∫ r in Ioc s t, B₂ r)
  have he := A₀.stability H hs ht hr n (by linarith)
  exact le_antisymm (by simpa [hz] using he) (A₀.gap_range H (hs.trans ht)).1

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
