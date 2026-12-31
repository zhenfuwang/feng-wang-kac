import FengWangKac.BoltzmannRightPeakTrade

/-! # Separating the velocity and angular powers in the probe cost -/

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

open Backward

def mixed (f : Velocity → ℝ) (ξ : Velocity) (r A δ : ℝ) (x : Event) :=
  (r⁻¹*speed x.1)^A * (arccos (cosine x.1 x.2)^δ * probe ξ r x.1.1) * product f f x.1

theorem mixed_nn (hf : PositiveDensity f) (hr : 0 < r) (ξ : Velocity) (A δ : ℝ) (x : Event) :
    0 ≤ mixed f ξ r A δ x :=
  mul_nonneg (mul_nonneg (rpow_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (speed_nonneg _)) _)
    (mul_nonneg (rpow_nonneg (arccos_nonneg _) _) (probe_pos _ _ _).le)) (product_pos hf _).le

theorem mixed_meas (hf : Measurable f) (ξ : Velocity) (r A δ : ℝ) :
    Measurable (mixed f ξ r A δ) := by
  have hp : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hs : Measurable (fun x : Event => r⁻¹*speed x.1) :=
    measurable_const.mul (continuous_speed.measurable.comp measurable_fst)
  exact ((hs.pow_const _).mul (((measurable_arccos.comp measurable_cosine).pow_const _).mul
    ((probe_meas ξ r).comp measurable_fst.fst))).mul (hp.comp measurable_fst)

theorem mixed_le (hf : PositiveDensity f) (hr : 0 < r)
    (b : Angular) (γ A δ : ℝ) (ξ : Velocity) (p : Pair) (σ : Direction) :
    full b γ (p,σ) * mixed f ξ r A δ (p,σ) ≤
      ((r⁻¹)^A * Backward.pairWeight γ A f ξ r p) * powerWeight b δ (dot (incoming p) σ) := by
  by_cases hs : speed p = 0
  · have he : full b γ (p,σ) = 0 := by simp [full,isotropic,hs]
    rw [he,zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (Backward.pair_nn hf _ _ _ _ _))
      (powerWeight_nonneg _ _ _)
  have hp := (speed_nonneg p).lt_of_ne (Ne.symm hs)
  rw [full_eq hs,mixed,Backward.pairWeight,powerWeight,Real.mul_rpow (by positivity) hp.le,
    rpow_add hp,cosine,dot]
  exact le_of_eq (by ring)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
