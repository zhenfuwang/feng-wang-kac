import FengWangKac.BoltzmannAdaptiveBarrier
import FengWangKac.BoltzmannAdaptivePolynomial

/-! # Excluding high pressure at a substantial cap by integrating the drift -/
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

theorem exclude (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hk : 0 < κ) (hu : κ ≤ 3)
    (he : κ = -(γ+ν₀)) (hm : Cone u κ ν₀ T K) (hwin : Window u κ ν₀ τ B T)
    (hB : 1 ≤ B) (hε : ε ∈ Ioc (0:ℝ) 1) (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hr : r ∈ Ioc (0:ℝ) 1) (hs : 0 ≤ s) (ht : t ≤ T) (h₀ : T-s ≤ r^ν₀/4)
    (hd : d ∈ Ioc (0:ℝ) τ) (h₁ : t-s = d*r^ν₀) (h₂ : d*(cost γ ν₀ κ G H C*K^2) ≤ ε)
    (h₃ : (∫ z in Ioc s t, Superlevel.tail (ε^(2:ℝ)*r^(κ-3)) (u z)) ≤
      1*(ε^(2:ℝ))^(1-P)*r^κ*(t-s)/2)
    (h : Config γ ν₀ κ l D G C H K B P ε d (1+pressure (u t) r κ y) Q) :
    sample (CapMass.cap r) (u t) y ≤ 2*ε*r^κ := by
  have hr' := hr.1
  have hε' := hε.1
  have hst : s ≤ t := sub_nonneg.mp (h₁.symm ▸ mul_nonneg hd.1.le (by positivity))
  have hQ := h.width
  have ha := mul_pos (show 0 < Q by linarith) hr'
  have hh (z : ℝ) (hz : z ∈ Icc s t) := hm r hr' z ⟨hs.trans hz.1,hz.2.trans ht⟩
    (by linarith [hz.1])
  have hy := (evolution_lip hl ha hr' hn y).mono
    (show Icc s t ⊆ Ici 0 from fun _ hz => hs.trans hz.1)
  have h₄ := hh s (left_mem_Icc.mpr hst)
  have h₅ := remote_bound h₄.density ha hr' hn y (h₄.cap hr')
  have h₆ := cost_pos S.soft hb.exponent.1 hg.size hC.size H κ
  have h₇ := hwin s t hs ht r hr' h₀ (h₁.trans_le (mul_le_mul_of_nonneg_right hd.2
    (by positivity))) y
  have h₈ := right_mem_Icc.mpr hst
  refine (centered (hl.density t (hs.trans hst)) ha hr' hn y).trans ?_
  rw [mul_assoc]
  refine barrier hy (excess_int hl hs (by positivity : 0 < ε^(2:ℝ)*r^(κ-3)) t)
    (fun _ _ => Superlevel.tail_nn _ _) h₁ hd.1 (by positivity) (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_right (hε.2.trans h₄.bound) (by positivity))
    (U := cost γ ν₀ κ G H C*K^2*r^κ) (M := 1*(ε^(2:ℝ))^(1-P)*r^κ)
    (by positivity) (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₂ (by positivity))
    h₅ h₃ ?_
  have hsub : Ioc s t ⊆ Ioi (0:ℝ) := fun _ hz => hs.trans_lt hz.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub le_rfl) (evolution_ae hl hb hν ha hr' hn y)] with z hz hz'
  intro hpeak
  obtain ⟨x,hx,hx'⟩ := hz'
  have hw := Ioc_subset_Icc_self hz
  have h₉ := h.rates hb hg S.soft hν hk hu he (hh z hw) hr' hr.2 hd.1 hB hε hC hH hn
    hx hpeak (CapMass.test_int hl hb hν (hs.trans hw.1) hr' x) (h₇ t h₈ z hw) (h₇ z hw t h₈)
  rw [hx']
  exact ⟨h₉.1,fun hg' => (h₉.2 hg').trans_eq (by ring)⟩

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
