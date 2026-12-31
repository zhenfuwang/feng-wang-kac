import FengWangKac.BoltzmannHSEayScales

/-! # Embedding the signed evolution window into two positive cylinders -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Layout
variable (Δ : Layout ν₀)

theorem span_small (ht : 0 < t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 ≤ t-2*Δ.wait r*r^ν₀ := by
  filter_upwards [eventually_short Δ.time ht 2,self_mem_nhdsWithin] with r hh hr
  rwa [Δ.span_eq hr]

theorem span_fit :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Δ.wait r*r^ν₀ ≤ (Δ.coarseRadius r)^ν₀ ∧
      2*Δ.wait r*r^ν₀ ≤ (Δ.range r*r)^ν₀ := by
  have hs := (Power.const 2).mul (Power.base (ν₀-Δ.e))
  filter_upwards [self_mem_nhdsWithin,
    (hs.small (by linarith [Δ.coarser] : Δ.q*ν₀ < 0+(ν₀-Δ.e))).unit,
    (hs.small (by linarith [Δ.wider] : (1-Δ.d)*ν₀ < 0+(ν₀-Δ.e))).unit] with r hr h₁ h₂
  have hr' := mem_Ioi.mp hr
  rw [Δ.span_eq hr',coarseRadius,Δ.width_eq hr',← Real.rpow_mul hr'.le,
    ← Real.rpow_mul hr'.le]
  exact ⟨h₁,h₂⟩

theorem span_first (H₀ : Setup u ν₀ X t) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∫ a in Ioc (t-2*Δ.wait r*r^ν₀) t, H₀.Q a) ≤ H₀.ceiling*(2*Δ.wait r*r^ν₀) := by
  have hh := (shift_left Δ.time (by norm_num : (0:ℝ) < 2) t).eventually
    (H₀.lebesgue H₀.ceiling (lt_add_one _))
  filter_upwards [hh,self_mem_nhdsWithin] with r he hr
  rw [sub_sub_cancel] at he
  rwa [Δ.span_eq hr]

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
