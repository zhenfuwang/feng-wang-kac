import FengWangKac.BoltzmannCriticalBandInterval

/-! # Comparison on an interval with a pressure bound at just one center -/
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

def Oscillation (f g : Velocity → ℝ) (n : ℕ) (κ ν₀ Q D r : ℝ) (y : Velocity) :=
  ∀ a ≥ r, maximum n (Q*a) a y f ≤ maximum n (Q*a) a y g + D*a^κ/a^ν₀

theorem oscillation (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (hm : ∀ t ∈ Icc s T, Mass (u t) κ K)
    (hC : Slope n C) (hH : Tilt n H) (hn : 3 ≤ n) (hQ : 512 ≤ Q)
    (hr : 0 < r) (hB : ∀ t ∈ Icc s T, pressure (u t) r κ y ≤ B)
    (h₁ : t₀ ∈ Icc s T) (h₂ : t ∈ Icc s T) :
    Oscillation (u t₀) (u t) n κ ν₀ Q (charge γ ν₀ G H C K Q*(1+B)*(T-s)) r y := by
  intro a ha
  have ha' := hr.trans_le ha
  have hq : 0 < Q := by linarith
  have hK := (hm t h₂).bound
  have h₀ := variation_nn S.soft hg.size hH.size hK ν₀ C Q
  have hz : 0 ≤ charge γ ν₀ G H C K Q := by unfold charge; positivity
  have hB' := (pressure_nn (hm t h₂).density r κ y).trans (hB t h₂)
  let E := charge γ ν₀ G H C K Q*a^κ*(1+B)/a^ν₀
  have hE : 0 ≤ E := by unfold E; positivity
  have hh : ∀ᵐ z ∂volume.restrict (Ioc s T), |deriv (evolution n (Q*a) a y u) z| ≤ E := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      rate_ae hl hb hg hν hk hu he hs hm hC hH hn hQ ha' y] with z hz' hd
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

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
