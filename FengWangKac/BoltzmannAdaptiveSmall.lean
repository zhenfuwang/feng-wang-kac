import FengWangKac.BoltzmannAdaptiveExclude
import FengWangKac.BoltzmannAdaptiveRescale

/-! # Pressure control at a cap above threshold in the terminal cone -/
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

theorem small (h : Averages u κ ν₀ T X r₀) (hl : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hT : 0 < T) :
    ∃ α > (0:ℝ), ∃ a > (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ t ≤ T, ∀ r ∈ Ioc (0:ℝ) (ε^α*a), T-t ≤ r^ν₀/8 → ∀ y,
        2*ε*r^κ < sample (CapMass.cap r) (u t) y → pressure (u t) r κ y ≤ ε^(-η) := by
  have hv := hb.exponent.1
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ < 3 := by linarith [S.soft.1]
  have hk' : 0 < κ := by linarith
  let α := 2/(3-κ)
  have hα : 0 < α := div_pos (by norm_num) (sub_pos.mpr hu)
  have hα' : -α*(κ-3) = 2 := by
    rw [neg_mul,← mul_neg,neg_sub]
    exact div_mul_cancel₀ _ (sub_pos.mpr hu).ne'
  let P := 2+α*(κ+ν₀)
  obtain ⟨K,hK,hm⟩ := h.cone hl hb hν hu.le he hT
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν
  obtain ⟨C,hC⟩ := slope_exists 3
  obtain ⟨H,hH⟩ := tilt 3
  obtain ⟨δ,B,hδ,hB,hw⟩ := window hl hb hg hν hk hu.le he hK hm
  have h₀ := cost_pos S.soft hv hg.size hC.size H κ
  obtain ⟨a,_,_,_,hs⟩ := h.seed hv hT hk' h₀
  have hK' := zero_lt_one.trans_le hK
  let τ := min (min δ (1/8)) ((cost γ ν₀ κ G H C*K^2)⁻¹)
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨η,hη,hp⟩ := polynomial hb hν hB hK hg.size hC.size γ κ P H τ
  have hr₀ := h.radius
  refine ⟨α,hα,min a r₀,lt_min hs.radius hr₀,η,hη,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,hp,enlarge hα hk' hv (show P = _ from rfl) hτ X]
    with ε hε hp' hx t ht r hr hrt y hy
  by_contra! hn
  have hn' : ε^(-η) ≤ 1+pressure (u t) r κ y := by linarith
  obtain ⟨Q,hq⟩ := hp' _ hn'
  have h₁ := hε.1
  have h₂ := hr.1
  have h₃ : r ≤ min a r₀ := hr.2.trans (mul_le_of_le_one_left (le_min hs.radius.le hr₀.le)
    (Real.rpow_le_one h₁.le hε.2 hα.le))
  have h₄ : ε^(-α)*r ≤ r₀ := by
    rw [Real.rpow_neg h₁.le,inv_mul_le_iff₀ (by positivity)]
    exact hr.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
  have h₅ : τ*ε ≤ min δ (1/8) := (mul_le_of_le_one_right hτ.le hε.2).trans (min_le_left _ _)
  have h₆ : T-(t-τ*ε*r^ν₀) ≤ r^ν₀/4 := by
    linarith only [hrt,mul_le_mul_of_nonneg_right (h₅.trans (min_le_right _ _))
      (Real.rpow_nonneg h₂.le ν₀)]
  have h₇ := (Real.rpow_le_rpow h₂.le (h₃.trans (min_le_left _ _)) hv.le).trans hs.time
  refine hy.not_ge (exclude hl hb hg hν hk' hu.le he hm hw hB hε hC hH (by decide)
    ⟨h₂,h₃.trans ((min_le_left _ _).trans hs.unit)⟩ (by linarith [Real.rpow_nonneg h₂.le ν₀])
    ht h₆ ⟨by positivity,h₅.trans (min_le_left _ _)⟩ (sub_sub_cancel _ _) ?_ ?_ hq)
  · rw [mul_right_comm]
    exact mul_le_of_le_one_left h₁.le (by
      have hτ' : τ ≤ (cost γ ν₀ κ G H C*K^2)⁻¹ := min_le_right _ _
      rw [← one_div,le_div_iff₀ (by positivity)] at hτ'
      exact hτ')
  exact h.enlarged hv hα hα' hε h₂ h₄ ht
    (by linarith only [h₆,Real.rpow_nonneg h₂.le ν₀]) (sub_le_self _ (by positivity))
    (sub_sub_cancel _ _) hx

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
