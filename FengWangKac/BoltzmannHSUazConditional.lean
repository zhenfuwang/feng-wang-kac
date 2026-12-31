import FengWangKac.BoltzmannHSUazTransfer

/-! # The conditional comparison inequality at any retained cutoff -/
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

theorem Parameters.conditional (P : Parameters γ κ n) (hc : Approximable C)
    (hf : Density f) (hh : Density h) (hk : InverseBound f K) (hK : 0 ≤ K)
    (hI : 0 ≤ I) (hi : FisherBound h I)
    (hγ : VerySoft γ) (hκ : VerySoft κ) (h₀ : κ < γ) (hb : FirstMoment b)
    (hq : Integrable (difference f) (full b γ).law) (m : ℕ)
    (hr : TransferBound (approximate b γ m) f B E₁) :
    conditional P.smoother f h (flux b γ f) (full b γ) P.M P.τ ≤
      priceOfReference P f b m + discrepancy (full b γ) (approximate b γ m) f +
        (E₁ + tailCost b γ κ K C m) * (1+I^2) +
        B * positiveMass f h + boundedRate b γ m * spreadError P.smoother h := by
  have ha := P.smoothing.selected_unit hf.measurable hh.measurable P.M P.τ
  have hw := approximate_bounded hb.folded hγ m
  have h₁ := reference_flow P.smoothing hf hh hw (approximate_le b γ m) hq P.M P.τ
  have h₂ := P.tail hc hf hh hk hK hI hi hγ hκ h₀ hb m
  have h₃ := (kato hw hf hh ha).trans (add_le_add
    (mul_le_mul_of_nonneg_right (P.smoothing.deficit_control P.capPos P.widthPos hf hh)
      hw.nonneg)
    (hr h I _ hh hI hi ha))
  unfold Comparison.conditional
  refine (le_of_eq ?_).trans ((add_le_add (add_le_add h₁ h₃) h₂).trans_eq ?_)
  · ring
  · unfold priceOfReference boundedRate spreadError
    ring

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
