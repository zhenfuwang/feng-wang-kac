import FengWangKac.BoltzmannRightPeakDrift
import FengWangKac.BoltzmannRightPeakTime

/-! # A bound for the relative drop of mass on the selected time interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

structure Witness (u : ℝ → Velocity → ℝ) (A s T ε : ℝ) (Z₁ : ℝ → ℝ) : Prop where
  meas : Measurable Z₁
  pos : ∀ r, 0 < Z₁ r
  tail : TailBound s T (fun y => (Z₁ y)^A) ε
  height : ∀ᵐ y ∂volume.restrict (Ioc s T), ∀ᵐ v ∂volume, u y v ≤ Z₁ y

def relativeCost (b : Angular) (C : ℝ) (P₂ : Powers γ ν₀ A) :=
  coefficient b C P₂ * timePrice P₂

theorem relative_nn (b : Angular) (hc : 0 < C) (P₂ : Powers γ ν₀ A) :
    0 ≤ relativeCost b C P₂ := mul_nonneg (coefficient_nn b hc P₂) (time_pos P₂).le

structure Local (u : ℝ → Velocity → ℝ) (P₂ : Powers γ ν₀ A)
    (ξ₁ : Velocity) (r X C t τ : ℝ) : Prop where
  mass : ∀ y ∈ Icc t τ, BallBound (u y) r (X^P₂.q) C (P₂.p*P₂.q)
  size : ∀ y ∈ Icc t τ, Backward.average (u y) ξ₁ r ≤ C*X*r^2

theorem drop (hl : S.Limit φ u) (hf : ∀ y ≥ 0, PositiveDensity (u y))
    (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (h : Witness u A s T ε Z₁) (hs : 0 ≤ s) (ht : s ≤ t) (hτ : t ≤ τ) (hT : τ ≤ T)
    (hr : 0 < r) (hx : X ∈ Ioc (0:ℝ) 1) (hc : π*4/3 ≤ C)
    (hK : 0 < K) (hε : ε ≤ K) (he : τ-t ≤ K*(r/X)^A)
    (hw : Local u P₂ ξ₁ r X C t τ) :
    Backward.average (u t) ξ₁ r ≤ Backward.average (u τ) ξ₁ r +
      relativeCost b C P₂ * K * X^(P₂.q-A) * (X*r^2) := by
  have hp := hx.1
  have hC := lt_of_lt_of_le (by positivity : 0 < π*4/3) hc
  have hi := Ioc_subset_Ioc ht hT
  have hn := coefficient_nn b hC P₂
  have hcost := (time_cost P₂ h.meas h.pos h.tail (div_pos hr hp) hK hε hi he).scale
    (by positivity : 0 ≤ coefficient b C P₂ * (X*r^2) * (r/X)^(-A) * X^(P₂.q-A))
  have heq : coefficient b C P₂ * (X*r^2) * (r/X)^(-A) * X^(P₂.q-A) *
      (timePrice P₂ * (K*(r/X)^A)) = relativeCost b C P₂ * K * X^(P₂.q-A) * (X*r^2) := by
    rw [Real.rpow_neg (div_pos hr hp).le,relativeCost]
    field_simp
  rw [heq] at hcost
  refine balance hl (hs.trans ht) hτ hr ξ₁ hcost ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae_restrict_of_subset hi h.height]
    with y hy hh
  have ht' := (hs.trans ht).trans hy.1.le
  exact drift P₂ hb S.soft (hf y ht') (hl.density _ ht') (hl.difference_integrable ht') hr hx hc
    (hw.mass y (Ioc_subset_Icc_self hy)) (h.pos y) hh (hw.size y (Ioc_subset_Icc_self hy))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
