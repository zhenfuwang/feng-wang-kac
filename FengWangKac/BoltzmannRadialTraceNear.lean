import FengWangKac.BoltzmannRadialTraceProbe

/-! # Charging only the excess product difference at short distances -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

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
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

open Backward

theorem near_drop (hr : 0 < r) (ha : 0 < A) (hu : A ≤ 1) (ε : ℝ)
    (ξ : Velocity) (x : Event) (hs : speed x.1 ≤ L*r)
    (hx : product f f (after x) ≤ product f f (before x)) :
    (product f f (before x)-product f f (after x)) *
      (probe ξ r (before x).1 - probe ξ r (after x).1) ≤
        4*ε*mixed f ξ r A A x + (r⁻¹)^A * large f A ε (L*r) x := by
  let E := Radial.excess ε (product f f (before x)) (product f f (after x))
  have hE : 0 ≤ E := le_max_right _ _
  have hw : product f f (before x)-product f f (after x) ≤
      4*ε*product f f (before x) + E :=
    (sub_le_iff_le_add'.mp (le_max_left _ _))
  have ht := mul_nonneg (rpow_nonneg (arccos_nonneg (cosine x.1 x.2)) A)
    (probe_pos ξ r x.1.1).le
  have hp : 0 ≤ (r⁻¹*speed x.1)^A :=
    rpow_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (speed_nonneg _)) _
  refine (mul_le_mul_of_nonneg_left (probe_shift hr ha hu ξ x) (sub_nonneg.mpr hx)).trans ?_
  refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hp ht)).trans ?_
  rw [add_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · unfold RightPeak.mixed before
    ring
  have hh := mul_le_mul_of_nonneg_left (probe_le hr ξ x.1.1)
    (mul_nonneg (mul_nonneg hE hp) (Real.rpow_nonneg (arccos_nonneg (cosine x.1 x.2)) A))
  rw [mul_one,mul_rpow (by positivity) (speed_nonneg _)] at hh
  rw [large,excess,if_pos hs,mul_rpow (by positivity) (speed_nonneg _)]
  change _ ≤ (r⁻¹)^A * (speed x.1^A * (arccos (cosine x.1 x.2)^A * E))
  linarith only [hh]

def allowance (f : Velocity → ℝ) (ξ : Velocity) (r A δ ε L : ℝ) (x : Event) :=
  ε*mixed f ξ r A δ x +
    (4*ε*mixed f ξ r A A x + (r⁻¹)^A * large f A ε (L*r) x)

theorem allowance_nn (hf : PositiveDensity f) (hr : 0 < r) (he : 0 < ε) (ξ : Velocity)
    (A δ L : ℝ) (x : Event) : 0 ≤ allowance f ξ r A δ ε L x :=
  add_nonneg (mul_nonneg he.le (mixed_nn hf hr _ _ _ _))
    (add_nonneg (mul_nonneg (by positivity) (mixed_nn hf hr _ _ _ _))
      (mul_nonneg (by positivity) (large_nn _ _ _ _ _)))

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
