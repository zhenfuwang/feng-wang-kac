import FengWangKac.BoltzmannSeedWeightControl

/-! # Dissipation costs on arbitrary intervals away from the initial time -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace WeightedSeed
open Relaxation Seed Fisher Fisher.PowerWeight
variable {b' : Angular} {j₀ k₀ i₀ : ℕ}

open PolynomialLimit

theorem intervals (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D) (j : ℕ) :
    ∃ i : ℕ, ∀ I > (0:ℝ), ∀ δ > (0:ℝ), ∀ N : ℝ, ∃ K > (0:ℝ),
      ∀ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄ (S : Scheme b γ f),
      γ₀ ≤ γ → information f ≤ I → moment 2 f ≤ I → moment (2*(i+6)) f ≤ N →
      ∀ᶠ n in atTop, ∀ s t, δ ≤ s → s ≤ t →
        (∫ r in s..t, PolynomialLimit.dissipation j S n r) ≤ K*(1+(t-s)) := by
  obtain ⟨i,hi⟩ := control h₀ hb j (2*(j+1))
  refine ⟨i,fun I hI δ hδ N => ?_⟩
  obtain ⟨P,hP,h⟩ := hi I hI δ hδ N
  let Q := 2*upper j (budget b) γ₀ * (1+I)^3 * (1+P)^3 * (1+P)
  have hQ : 0 < Q := by
    have := upper_pos j (budget_pos b) γ₀
    unfold Q
    positivity
  refine ⟨4*(P+Q),by positivity,?_⟩
  intro γ f S hγ hi he hn
  filter_upwards [h S hγ hi he hn,Seed.eventual S hb] with n hx hw
  intro s t hs hst
  have hk (r) (hr : r ∈ Icc s t) : PowerWeight.charge j
      (2*PowerWeight.price j (S.law n) (exponent γ n)) 3 (S.path n r) ≤ Q := by
    have h₁ := hs.trans hr.1
    have h₂ := hδ.le.trans h₁
    obtain ⟨ha,hb'⟩ := hx r h₁
    have hc := hb' _ le_rfl
    have hd := (S.information n h₂).trans hi
    have hp := price_le j hw h₀ (S.kinetic n) (hγ.trans (exponent_range S.below n).1.le)
    have hupper := upper_pos j (budget_pos b) γ₀
    have hprice := PowerWeight.price_pos j (S.law n) (exponent γ n)
    have hinfo := Weighted.information_nonnegative (S.path n r)
    have hmom := Relaxation.moment_nonneg (S.positive n h₂) (2*(j+1))
    have := info_nonneg j (S.path n r)
    unfold PowerWeight.charge Q
    gcongr
  have hh := subinterval j S n (hδ.le.trans hs) hst hk
  linarith only [hh,(hx s hs).1,info_nonneg j (S.path n t),hQ,
    mul_nonneg hP.le (sub_nonneg.mpr hst)]

end WeightedSeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
