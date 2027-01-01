import FengWangKac.BoltzmannAdaptiveWatch
import FengWangKac.BoltzmannAdaptiveRecover

/-! # Transferring negative drift to the smaller scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

theorem step_ae (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hF : ∀ t ≥ 0, CapMass.LowerBall (u t) c₀)
    (hH : 0 ≤ s) (hst : T-s = δ*(R*r)^ν₀)
    (hm : ∀ z ∈ Icc s T, Growth (u z) κ M (R*r)) (hM : 1 ≤ M)
    (hbounds : LocalBounds κ ν₀ γ G H M B τ B₀ P δ Q R α) (hB : Strip u κ P Q R (R*r) y s T)
    (hh : maximum n (Q*(R*r)) (R*r) y (u T) ≤ ε*(R*r)^κ) :
    ∀ᵐ t ∂volume.restrict (Ioc s T),
      ε*r^κ ≤ evolution n (Q*r) r y u t →
        deriv (evolution n (Q*r) r y u) t +
          speed (rate c₀ l ν₀ Y) K ν₀ r * evolution n (Q*r) r y u t ≤ 0 := by
  have hq' := mul_pos (zero_lt_one.trans_le hw.geometry.wide) hr
  have ha := mul_pos (zero_lt_one.trans hw.strict) hr
  have he' : Ioc s T ⊆ Ioi (0:ℝ) := fun t h => hH.trans_lt h.1
  have hn' : 1 ≤ n := by omega
  have hk' : 0 < κ := by linarith
  have hrec := recover hl hb hg hν hk' he h₀ hn' hw ha hH hst hm hM hbounds hB hh
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono he' le_rfl)
    (evolution_ae hl hb hν hq' hr hn' y)] with t ht' h
  obtain ⟨x,hx,hx'⟩ := h
  have h₁ := hH.trans ht'.1.le
  have ht := Ioc_subset_Icc_self ht'
  intro hz
  have hv : evolution n (Q*r) r y u t = focused n (Q*r) r y (u t) x := hx.eq
  rw [hv] at hz
  have hh₀ := contract (hm _ ht) hbounds.mass S.soft
    hb hg hν hk he hc hs h₀ hn hw hr hu hq hy (CapMass.test_int hl hb hν h₁ hr x)
    (hF _ h₁) (hB _ ht x) (hrec _ ht) hx hz
  rw [hx',hv,focused]
  linarith only [mul_le_mul_of_nonneg_left hh₀ (shade_pos hq' n x y).le]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
