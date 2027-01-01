import FengWangKac.BoltzmannApproxCapsParameters

/-! # Damping at a common cap contact, uniform in the approximation index -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace ApproximationCaps
open CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {π₁ : Powers κ ν₀ j} {π₂ : Powers κ ν₁ j}

variable {U₁ : Estimates b γ κ ν₀ j c₀} {U₂ : Estimates (S.law 0) γ κ ν₁ j c₀}

theorem combine (hθ : θ ∈ Ioc (0:ℝ) (1/2)) (hp : 0 ≤ P)
    (h₁ : X + P ≤ 0) (h₂ : Y ≤ 0) :
    (1-θ)*X + θ*Y + P/2 ≤ 0 := by
  linarith only [mul_nonpos_of_nonneg_of_nonpos (by linarith [hθ.2] : 0 ≤ 1-θ) h₁,
    mul_nonpos_of_nonneg_of_nonpos hθ.1.le h₂,mul_le_mul_of_nonneg_right hθ.2 hp]

theorem decrease (hi : share S i ∈ Ioc (0:ℝ) (1/2))
    (hκ : 0 < κ) (hj : κ < j) (ha : a ∈ Ioc (0:ℝ) 1)
    (hr₁ : Prepared U₁ P δ ρ) (hr₂ : Prepared U₂ P δ ρ)
    (ht : 0 ≤ t) (hs : CapMass.Scales (S.path i t) a κ j (ρ^U₁.orders.q))
    (hx : AtPeak (S.path i t) (a*ρ) x) (hF : LowerBall (S.path i t) c₀)
    (hw : Control (S.path i t) κ a P ε n)
    (hε : ε ≤ 1) (hn : 0 < n) (hn₁ : j ≤ U₁.orders.η*n) (hn₂ : j ≤ U₂.orders.η*n)
    (hz : a^κ * ρ^j ≤ sample (CapMass.cap (a*ρ)) (S.path i t) x) :
    CapMass.motion (S.law i) (exponent γ i) (S.path i t) x (a*ρ) +
      CapMass.factor U₁.orders a (U₁.c/2) ρ * sample (CapMass.cap (a*ρ)) (S.path i t) x ≤ 0 := by
  have hρ := hr₁.1.small.1
  have hp := mul_pos ha.1 hρ
  have hf := S.densities i ht
  obtain ⟨_,_,_,_,_,hg⟩ := S.slice i ht
  have hγ := S.kinetic i
  have he := (exponent_range S.below i).1.le
  have h₁ := hr₁.decrease (slice_test hg S.base hγ hp x) hf S.soft hγ he hκ hj ha
    hs hx hF hw hε hn hn₁ hz
  rw [U₁.step,← U₂.step] at hs
  have h₂ := hr₂.decrease (slice_test hg (S.first_law 0) hγ hp x) hf S.soft hγ he hκ hj ha
    hs hx hF hw hε hn hn₂ hz
  have hz' := CapMass.cap_nonneg hf (a*ρ) x
  have h₂' := (le_add_of_nonneg_right
    (mul_nonneg (U₂.orders.factor_pos ha.1 U₂.positive hρ).le hz')).trans h₂
  have H := combine hi (mul_nonneg (U₁.orders.factor_pos ha.1 U₁.positive hρ).le hz') h₁ h₂'
  rw [mixed_motion S i hg hγ hp]
  refine le_trans (le_of_eq ?_) H
  unfold CapMass.factor
  ring

end ApproximationCaps
end FengWangKac.Boltzmann.Continuation.Viscosity
