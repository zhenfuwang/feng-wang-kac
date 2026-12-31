import FengWangKac.BoltzmannHSUbaCost

/-! # Measurability of the true total variation from the hierarchy evolution -/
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

def mixtureGap (A₀ : Mixture b γ f I U₀) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  total (A₀.mix t) (u t)

theorem Diagonal.distance (hd : Diagonal D₁) (Λ₀ : DeFinetti Y I) (hf : Density f) :
    Tendsto (fun i => value Λ₀ (D₁ i).smoother (D₁ i).M (D₁ i).τ f) atTop
      (𝓝 (total Λ₀ f)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun j => (D₁ j).smoothing.total_error Λ₀ hf (D₁ j).capPos (D₁ j).widthPos) ?_)
  simpa only [add_zero] using (hd.regular hf).add (hd.mixed Λ₀)

theorem Mixture.gap_range (A₀ : Mixture b γ f I U₀)
    (H : S.Limit φ u) (ht : 0 ≤ t) : mixtureGap A₀ u t ∈ Icc (0:ℝ) 1 :=
  total_range (A₀.mix t) (H.density t ht)

theorem Mixture.gap_measurable (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (t : ℝ) :
    AEStronglyMeasurable (mixtureGap A₀ u) (volume.restrict (Ioc s t)) := by
  obtain ⟨κ,h₁,h₂⟩ := exists_between S.soft.1
  obtain ⟨n,P,hd⟩ := diagonal (show VerySoft κ from ⟨h₁,h₂.le.trans S.soft.2⟩) h₂
  let X := fun i => variationAt A₀ (P i).smoother (P i).M (P i).τ u
  refine aestronglyMeasurable_of_tendsto_ae (f := X) atTop (fun i => ?_) ?_
  · obtain ⟨K,hg⟩ := (P i).localizer
    have hc := A₀.value_continuous hg (P i).capPos (P i).widthPos H
    exact (hc.mono (fun _ hr => hs.trans hr.1.le)).aestronglyMeasurable measurableSet_Ioc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact hd.distance (A₀.mix r) (H.density r (hs.trans hr.1.le))

theorem Mixture.gap_mul_int (A₀ : Mixture b γ f I U₀) (H : S.Limit φ u)
    (hs : 0 ≤ s) (hi : IntegrableOn Z (Ioc s t)) :
    IntegrableOn (fun r => Z r * mixtureGap A₀ u r) (Ioc s t) := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul (A₀.gap_measurable H hs t)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hx := A₀.gap_range H (hs.trans hr.1.le)
  rw [norm_mul,Real.norm_of_nonneg hx.1]
  exact mul_le_of_le_one_right (norm_nonneg _) hx.2

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
