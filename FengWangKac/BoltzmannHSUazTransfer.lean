import FengWangKac.BoltzmannHSUazParameters

/-! # A flexible transfer hypothesis with a mean-Fisher remainder -/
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

def TransferBound (W : Rate) (f : Velocity → ℝ) (B E : ℝ) : Prop :=
  ∀ h H ψ, Density h → 0 ≤ H → FisherBound h H → UnitTest ψ →
    transfer W f h ψ ≤ B * positiveMass f h + E * (1+H^2)

theorem RowBound.transfer (hr : RowBound W f B) (hf : Density f) :
    TransferBound W f (2*B) 0 := by
  intro h H ψ hh _ _ ha
  exact (transfer_bound hr hf hh ha).trans_eq
    (by rw [distance_positiveMass hf hh]; ring)

def tailCost (b : Angular) (γ κ K C : ℝ) (m : ℕ) :=
  coefficient (4*K+1) * C * tailPrice b γ κ (fraction m)

theorem tailCost_nonneg (hb : FirstMoment b) (hK : 0 ≤ K) (hc : Approximable C)
    (γ κ : ℝ) (m : ℕ) : 0 ≤ tailCost b γ κ K C m :=
  mul_nonneg (mul_nonneg (coefficient_pos (by positivity)).le (zero_le_one.trans hc.1))
    (tailPrice_nn hb γ κ (fraction_range m).1)

theorem tailCost_zero (hb : FirstMoment b) (h₀ : κ < γ) (K C : ℝ) :
    Tendsto (tailCost b γ κ K C) atTop (𝓝 0) := by
  simpa only [tailCost,mul_zero] using
    (tailPrice_zero hb h₀).const_mul (coefficient (4*K+1)*C)

theorem Parameters.tail (P : Parameters γ κ n) (hc : Approximable C)
    (hf : Density f) (hh : Density h) (hk : InverseBound f K) (hK : 0 ≤ K)
    (hI : 0 ≤ I) (hi : FisherBound h I)
    (hγ : VerySoft γ) (hκ : VerySoft κ) (h₀ : κ < γ) (hb : FirstMoment b) (m : ℕ) :
    flow (approximate b γ m) h (selected P.smoother f h P.M P.τ) -
      flow (full b γ) h (selected P.smoother f h P.M P.τ) ≤
        tailCost b γ κ K C m * (1+I^2) := by
  have ha := select_admissible hf hh hk P.capPos P.widthPos P.radius n
  have ht := hc.action hh hI hi hγ hκ h₀ hb ha (by positivity) P.tame
    P.affordable P.lower m
  exact ht.trans_eq (by unfold tailCost; ring)

def boundedRate (b : Angular) (γ : ℝ) (m : ℕ) :=
  frequencyBound b γ (fraction m)

theorem boundedRate_nonneg (hb : b.Folded) (hγ : VerySoft γ) (m : ℕ) :
    0 ≤ boundedRate b γ m := (approximate_bounded hb hγ m).nonneg

def priceOfReference (P : Parameters γ κ n) (f : Velocity → ℝ)
    (b : Angular) (m : ℕ) :=
  gateError P.M f (flux b γ f) + spreadError P.smoother (flux b γ f) +
    boundedRate b γ m * (regularError P.M P.τ f + spreadError P.smoother f)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
