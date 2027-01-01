import FengWangKac.BoltzmannPhysicalPeakContinuity

/-! # One physical coefficient controls all sufficiently fine regularizations on a regular compact interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

theorem transfer (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : Icc s t ⊆ smoothTimes u) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc s t, ∀ v,
      Expected volume (potential i (S.path (φ n) r) v (2+ν₀))
        (1+coeff S φ i (2+ν₀) r) := by
  have hu : Icc s t ⊆ Ici 0 := fun r hr => (show 0 < r from (he hr).1).le
  have hf := FullRange.compact H.small hb hl isCompact_Icc he
  obtain ⟨K,hK,hk,hk'⟩ := hf.bound (hf.values hu hl) (i+4) 0
  have hi : Icc s t ⊆ Icc 0 t := fun r hr => ⟨hu hr,hr.2⟩
  have hh := hf.strong_version hi hl
  let Z := Decay.mass 4 (-(2+ν₀))
  have hz : 0 ≤ Z := Decay.mass_nonneg _ _
  let ε := (1+Z)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have h₁ : ε*Z ≤ 1 := by
    unfold ε
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  filter_upwards [hh (i+4) 0 ε hε] with n hn r hr v
  have hm := (S.densities (φ n) (hu hr)).measurable
  have hm' := ((version_limit hl).density _ (hu hr)).measurable
  have hc := soft_order H
  have ha := (hk n r hr).size
  have hb' := (hk' r hr).size
  have h₂ := increment hc hK hK hε.le hm hm' ha hb' (hn r hr).size
  refine ⟨(integrable_norm_iff (potential_meas _ hm v _).aestronglyMeasurable).mp
    (estimate hc hK hm ha v).integrable,?_⟩
  rw [add_comm (1:ℝ)]
  exact (value_le hc hK hm ha v).trans (h₂.trans (add_le_add le_rfl h₁))

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
