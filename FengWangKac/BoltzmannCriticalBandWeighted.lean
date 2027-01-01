import FengWangKac.BoltzmannCriticalBandRemote

/-! # Uniformly vanishing weighted critical mass at all velocity centers -/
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

theorem Remote.far (h : Remote u κ j ε τ T a θ) (hθ : 0 < θ) :
    ∃ Y > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a,
      ∀ y, Y ≤ bracket y → (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < z at hz
  refine ⟨z^(-θ),by positivity,?_⟩
  intro t ht r hr y hy
  have hb := bracket_pos y
  have he : (-1/θ)* -θ = 1 := by field_simp
  have h₁ : (bracket y^(-1/θ))^(-θ) = bracket y := by
    rw [← Real.rpow_mul hb.le,he,Real.rpow_one]
  have h₂ : bracket y^(-1/θ) ≤ z := by
    have h' := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz _) hy
      (show -1/θ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
    rwa [← Real.rpow_mul hz.le,mul_comm (-θ),he,Real.rpow_one] at h'
  exact hz' (show bracket y^(-1/θ) ∈ Ioc (0:ℝ) z from ⟨by positivity,h₂⟩)
    t ht r hr y h₁.symm

theorem weighted_cap (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hp : (κ-3)*(1-P) = κ)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : ∀ t ∈ Icc s T, BalanceTail.Decay (u t) P X)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, ∀ y,
      (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨a,ha,θ,hθ,h⟩ := remote hl hb hk he hp hs hτ hw hj hε
  obtain ⟨Y,hY,hfar⟩ := h.far hθ
  obtain ⟨a',ha',hnear⟩ := vanishing hl hb hk he hp hs hτ hw hY.le
    (show 0 < ε/(Y^j)^3 by positivity)
  refine ⟨min a a',lt_min ha ha',?_⟩
  intro t ht r hr y
  rcases le_total Y (bracket y) with hy|hy
  · exact hfar t ht r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩ y hy
  have h₀ := bracket_pos y
  have hf := hl.density t (hs.trans (hτ.le.trans ht.1))
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg h₀.le j)
    (Real.rpow_le_rpow h₀.le hy hj.le) 3
  refine (mul_le_mul h₁ (hnear t ht r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    y ((norm_le_bracket y).trans hy)) (CapMass.cap_nonneg hf _ _) (by positivity)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
