import FengWangKac.BoltzmannCriticalBandAbsolute

/-! # A bound for the time derivative using pressure at the fixed center -/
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

def charge (γ ν₀ G H C K Q : ℝ) :=
  variation γ ν₀ G H C K Q * (2*Q)^3

theorem weight_pressure (hf : Density f) (hk : 0 < κ) (hu : κ ≤ 3)
    (hr : 0 < r) (hQ : 1 ≤ Q) (hn : 3 ≤ n) (x y : Velocity) :
    shade n (Q*r) y x * (1 + pressure f r κ x) ≤ (2*Q)^3 * (1 + pressure f r κ y) := by
  have h := displaced hf hk hu hr hr hQ (le_mul_of_one_le_left hr.le hQ) hn y x
  rw [shade_swap] at h
  have hq := mul_pos (zero_lt_one.trans_le hQ) hr
  rw [mul_add,mul_add,mul_one,mul_one]
  exact add_le_add ((shade_le hq n x y).trans (one_le_pow₀ (by linarith))) h

theorem rate_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (hm : ∀ t ∈ Icc s T, Mass (u t) κ K)
    (hC : Slope n C) (hH : Tilt n H) (hn : 3 ≤ n) (hQ : 512 ≤ Q)
    (hr : 0 < r) (y : Velocity) :
    ∀ᵐ t ∂volume.restrict (Ioc s T), r^ν₀ * |deriv (evolution n (Q*r) r y u) t| ≤
      charge γ ν₀ G H C K Q * r^κ * (1 + pressure (u t) r κ y) := by
  have ha := mul_pos (show 0 < Q by linarith) hr
  have hsub : Ioc s T ⊆ Ioi (0:ℝ) := fun _ ht => hs.trans_lt ht.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub le_rfl)
    (evolution_ae hl hb hν ha hr (by omega : 1 ≤ n) y)] with t ht ht'
  obtain ⟨x,hx,hx'⟩ := ht'
  have h := hm t (Ioc_subset_Icc_self ht)
  have hz := shade_pos ha n x y
  rw [hx',abs_mul,abs_of_pos hz,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (absolute hg ⟨hb.exponent.1,hν⟩ S.soft hk he
    h hC hH hr hQ hx (CapMass.test_int hl hb hν (hs.trans ht.1.le) hr x)) hz.le).trans ?_
  have hq := variation_nn S.soft hg.size hH.size h.bound ν₀ C Q
  have h₁ := weight_pressure h.density hk hu hr (by linarith : 1 ≤ Q) hn x y
  unfold charge
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq (Real.rpow_nonneg hr.le κ))]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
