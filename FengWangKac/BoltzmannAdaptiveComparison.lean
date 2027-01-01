import FengWangKac.BoltzmannAdaptiveVariation

/-! # Controlling changes of the localized envelope above a lower radius -/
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

theorem rate_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (hm : ∀ t ∈ Icc s T, Growth (u t) κ K r)
    (hC : Slope n C) (hH : Tilt n H) (hn : 3 ≤ n) (hQ : 512 ≤ Q)
    (hr : 0 < r) (y : Velocity) :
    ∀ᵐ t ∂volume.restrict (Ioc s T), r^ν₀ * |deriv (evolution n (Q*r) r y u) t| ≤
      CriticalBand.charge γ ν₀ G H C K Q * r^κ * (1 + pressure (u t) r κ y) := by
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
  unfold CriticalBand.charge
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hq (Real.rpow_nonneg hr.le κ))]

theorem oscillation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (hm : ∀ t ∈ Icc s T, Growth (u t) κ K r)
    (hC : Slope n C) (hH : Tilt n H) (hn : 3 ≤ n) (hQ : 512 ≤ Q)
    (hr : 0 < r) (hB : ∀ t ∈ Icc s T, pressure (u t) r κ y ≤ B)
    (h₁ : t₀ ∈ Icc s T) (h₂ : t ∈ Icc s T) :
    Oscillation (u t₀) (u t) n κ ν₀ Q (CriticalBand.charge γ ν₀ G H C K Q*(1+B)*(T-s)) r y := by
  intro a ha
  have ha' := hr.trans_le ha
  have hq : 0 < Q := by linarith
  have hK := (hm t h₂).bound
  have h₀ := variation_nn S.soft hg.size hH.size hK ν₀ C Q
  have hz : 0 ≤ CriticalBand.charge γ ν₀ G H C K Q := by unfold CriticalBand.charge; positivity
  have hB' := (pressure_nn (hm t h₂).density r κ y).trans (hB t h₂)
  let E := CriticalBand.charge γ ν₀ G H C K Q*a^κ*(1+B)/a^ν₀
  have hE : 0 ≤ E := by unfold E; positivity
  have hh : ∀ᵐ z ∂volume.restrict (Ioc s T), |deriv (evolution n (Q*a) a y u) z| ≤ E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      rate_ae hl hb hg hν hk hu he hs (fun z hz => (hm z hz).above ha) hC hH hn hQ ha' y] with z hz' hd
    have ht := Ioc_subset_Icc_self hz'
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ha' ν₀)).mpr
    rw [mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      ((decreasing (hm z ht).density hk hr ha y).trans (hB z ht))) (by positivity))
  have hv := (evolution_lip hl (mul_pos hq ha') ha' (by omega : 1 ≤ n) y).mono
    (show Icc s T ⊆ Ici 0 from fun _ ht => hs.trans ht.1)
  refine (either hv hE hh h₁ h₂).trans_eq ?_
  unfold E evolution
  ring

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
