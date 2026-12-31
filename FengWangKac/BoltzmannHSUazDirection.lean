import FengWangKac.BoltzmannHSUazConditional
import FengWangKac.BoltzmannHSUazMass

/-! # Averaging the comparison with exactly the mean Fisher remainder -/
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

theorem mean_budget (Λ₀ : DeFinetti Y I) (hf : Density f) (hg : Smoothing g K 1)
    {X : Sample → ℝ} (hi : Integrable X Λ₀.μ) (hE : 0 ≤ E₁)
    (h : ∀ ξ J, 0 ≤ J → FisherBound (Λ₀.f ξ) J →
      X ξ ≤ C + E₁ * (1+J^2) + B * positiveMass f (Λ₀.f ξ) + R * spreadError g (Λ₀.f ξ)) :
    (∫ ξ, X ξ ∂Λ₀.μ) ≤ C + E₁ * (1+I^2) + B * total Λ₀ f + R * smoothingLoss Λ₀ g := by
  obtain ⟨J,_,hJ,hq⟩ := Λ₀.fisher
  have hn := ((Expected.const Λ₀.μ C).add (((Expected.const Λ₀.μ 1).add hJ).scale hE))
  have hx := (total_int Λ₀ hf).const_mul B
  have hy := (loss_int Λ₀ hg).const_mul R
  refine (integral_mono_ae hi ((hn.integrable.add'' hx).add'' hy) ?_).trans ?_
  · filter_upwards [hq] with ξ hξ
    exact h ξ _ hξ.1 hξ.2
  rw [integral_add (hn.integrable.add'' hx) hy,integral_add hn.integrable hx,
    integral_const_mul,integral_const_mul]
  exact add_le_add_right (add_le_add_right hn.le _) _

theorem Parameters.direction (P : Parameters γ κ n) (hc : Approximable C)
    (Λ₀ : DeFinetti Y I) (hf : Density f) (hk : InverseBound f K) (hK : 0 ≤ K)
    (hγ : VerySoft γ) (hκ : VerySoft κ) (h₀ : κ < γ) (hb : FirstMoment b)
    (hq : Integrable (difference f) (full b γ).law) (m : ℕ)
    (hr : TransferBound (approximate b γ m) f B E₁) (hE : 0 ≤ E₁) :
    direction Λ₀ P.smoother (full b γ) P.M P.τ f (flux b γ f) ≤
      priceOfReference P f b m + discrepancy (full b γ) (approximate b γ m) f +
        (E₁ + tailCost b γ κ K C m) * (1+I^2) + B * total Λ₀ f +
          boundedRate b γ m * smoothingLoss Λ₀ P.smoother := by
  obtain ⟨L,hg⟩ := P.localizer
  obtain ⟨hi,he⟩ := hg.direction_eq P.smoothing Λ₀ hb hγ P.capPos P.widthPos hf
    (TimeScore.flux_meas b γ hf.measurable) (flux_integrable hq)
  rw [he]
  exact mean_budget Λ₀ hf P.smoothing hi
    (add_nonneg hE (tailCost_nonneg hb hK hc _ _ _)) (fun ξ J hJ hj =>
      P.conditional hc hf (Λ₀.density ξ) hk hK hJ hj hγ hκ h₀ hb hq m hr)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
