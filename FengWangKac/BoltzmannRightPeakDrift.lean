import FengWangKac.BoltzmannRightPeakPowers
import FengWangKac.BoltzmannRightPeakChange

/-! # Loss of a selected average over its natural time scale -/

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

def coefficient (b : Angular) (C : ℝ) (P₂ : Powers γ ν₀ A) :=
  angleMoment b P₂.δ * spatial C (P₂.p*P₂.q) P₂.θ * C

theorem coefficient_nn (b : Angular) (hC : 0 < C) (P₂ : Powers γ ν₀ A) :
    0 ≤ coefficient b C P₂ :=
  mul_nonneg (mul_nonneg (angleMoment_nonneg _ _)
    (spatial_pos hC P₂.gap (P₂.low.trans P₂.sub)).le) hC.le

theorem identity (P₂ : Powers γ ν₀ A) (hr : 0 < r) (hx : 0 < X) :
    (r⁻¹)^P₂.δ * angleMoment b P₂.δ *
      (spatial C (P₂.p*P₂.q) P₂.θ * X^P₂.q * r^(-P₂.θ) * Z) * (C*X*r^2) =
      (coefficient b C P₂ * (X*r^2) * (r/X)^(-A) * X^(P₂.q-A)) * Z := by
  have he : r^(-P₂.δ) * r^(-P₂.θ) = r^(-A) := by
    rw [← Real.rpow_add hr,show -P₂.δ + -P₂.θ = -A by linarith only [P₂.balance]]
  rw [Real.inv_rpow hr.le,← Real.rpow_neg hr.le,Real.div_rpow hr.le hx.le,
    ← he,Real.rpow_neg hx.le,div_inv_eq_mul,Real.rpow_sub hx,coefficient]
  field_simp

theorem drift (P₂ : Powers γ ν₀ A) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hf : PositiveDensity f) (hg : Density f)
    (hi : Integrable (Viscosity.difference f) (full b γ).law)
    (hr : 0 < r) (hx : X ∈ Ioc (0:ℝ) 1) (hc : π*4/3 ≤ C)
    (h : BallBound f r (X^P₂.q) C (P₂.p*P₂.q))
    (hZ : 0 < Z) (hh : ∀ᵐ v ∂volume, f v ≤ Z)
    (hu : Backward.average f ξ₁ r ≤ C*X*r^2) :
    -Backward.average (flux b γ f) ξ₁ r ≤
      (coefficient b C P₂ * (X*r^2) * (r/X)^(-A) * X^(P₂.q-A)) * amplify (r/X) P₂.θ Z := by
  have hw := frequency hg hr hx P₂.qsub.le hc
    (mul_pos P₂.ppos (P₂.pos.trans P₂.high)).le P₂.gap (P₂.low.trans P₂.sub)
    (by linarith only [P₂.kinetic,P₂.balance] : γ+P₂.δ = -(2+P₂.θ)) h hZ hh
  have hC := lt_of_lt_of_le (by positivity : 0 < π*4/3) hc
  have hs := spatial_pos hC P₂.gap (P₂.low.trans P₂.sub)
  have hz := amplify_nn (div_pos hr hx.1) hZ P₂.θ
  have hp := hx.1
  have hd := RightPeak.lower hb hγ P₂.delta.1 P₂.delta.2 P₂.angle hf hg.measurable
    (by positivity) hw hi ξ₁ hr
  have ha := angleMoment_nonneg b P₂.δ
  exact (neg_le.mp hd).trans
    ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (identity P₂ hr hp))

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
