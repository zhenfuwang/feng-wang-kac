import FengWangKac.BoltzmannLogMorreyWeights
import FengWangKac.BoltzmannLogMorreyLocalized

/-! # Pointwise choice of the angular and localization scales -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

open CriticalBand

/-- Each center can use its own enlargement. The large product of the
enlargement and localization scales costs only a fixed velocity power. -/
structure Plan (γ κ ν₀ G H C c₀ l B U s p : ℝ) (n : ℕ) : Prop where
  offset : 1 ≤ U
  positive : 0 < s
  heavy : s ≤ p
  slow : ∀ ⦃y z : Velocity⦄, ‖z-y‖ ≤ 1 → (size U z)^(-s) ≤ 2*(size U y)^(-s)
  scales : ∀ y, ∃ P Y δ R K A L Q : ℝ,
    Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ (l/2) ν₀ Y) ((size U y)^(-s)) R K A L Q ∧
    B ≤ P ∧ 2 ≤ R ∧ 2+‖y‖ ≤ Y ∧ (size U y)^(-p) ≤ (size U y)^(-s)*(Q*R)^(-κ)

variable {w₀ : Indices γ₁ ν₀}

def order (w₀ : Indices γ₁ ν₀) (κ θ : ℝ) := (w₀.m+(w₀.q+1)*κ)/θ

theorem price_identity (w₀ : Indices γ₁ ν₀) (hU : 1 ≤ U) (x : Velocity) (θ κ : ℝ) :
    (size U x)^(-(order w₀ κ θ)) = (size U x)^(-(w₀.m/θ)) *
      ((knob U θ x)^(-w₀.q)*(knob U θ x)^(-1:ℝ))^(-κ) := by
  have hr := knob_pos hU θ x
  rw [← Real.rpow_add hr,← Real.rpow_mul hr.le,knob_scale hU,← Real.rpow_add (size_pos hU _)]
  unfold order
  congr 1
  ring

theorem design (h : Margin w₀ κ μ θ) (hk : 0 < κ) (hc : 0 < c₀) (hl : 0 < l)
    (hB : 1 ≤ B) (γ G H C : ℝ) :
    ∀ᶠ U in atTop, Plan γ κ ν₀ G H C c₀ l B U (w₀.m/θ) (order w₀ κ θ) w₀.n := by
  have hs := div_pos w₀.scale h.growth
  obtain ⟨D₀,hD,hslow⟩ := gentle hs
  have ht := h.tune hc (half_pos hl) zero_lt_one (zero_lt_one.trans_le hB)
    (CapMass.nearCost γ G) H C G
  obtain ⟨d,hd,hd'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp ht
  have hθ := h.growth
  filter_upwards [eventually_ge_atTop D₀,large_cost (inv_pos.mpr hθ)
    (lt_min hd (by norm_num : (0:ℝ) < 1/2)) 1] with U hU hsmall
  have hu := hD.trans hU
  have hq : 0 < w₀.q+1 := by linarith [w₀.aperture,w₀.split,w₀.spread]
  refine ⟨hu,hs,div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hq.le hk.le)) hθ.le,hslow hU,?_⟩
  intro y
  have hr := knob_pos hu θ y
  rw [one_mul] at hsmall
  have hu' : knob U θ y ≤ min d (1/2) :=
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hu) (size_ge U y)
      (by exact neg_nonpos.mpr (inv_pos.mpr hθ).le)).trans hsmall
  have hw := hd' (show knob U θ y ∈ Ioc (0:ℝ) d from ⟨hr,hu'.trans (min_le_left _ _)⟩)
  change Parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at hw
  rw [knob_scale hu θ w₀.m] at hw
  refine ⟨_,_,_,_,_,_,_,_,hw,?_,?_,knob_center hu hθ y,(price_identity w₀ hu y θ κ).le⟩
  · refine le_mul_of_one_le_right (zero_le_one.trans hB) ?_
    exact (Real.rpow_zero _).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hr
      (hu'.trans ((min_le_right _ _).trans (by norm_num))) (neg_nonpos.mpr h.positive.le))
  rw [Real.rpow_neg hr.le,Real.rpow_one,← one_div,le_div_iff₀ hr]
  linarith only [hu'.trans (min_le_right _ _)]

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
