import FengWangKac.BoltzmannAdaptiveVanish
import FengWangKac.BoltzmannAdaptiveRemote

/-! # Uniform weighted vanishing of ball masses in the terminal cone -/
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

theorem Remote.far (h : Remote u κ ν₀ j ε τ T a θ) (hθ : 0 < θ) :
    ∃ Y > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, T-t ≤ r^ν₀/8 →
      ∀ y, Y ≤ bracket y → (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨z,hz,hz'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  change 0 < z at hz
  refine ⟨z^(-θ),by positivity,?_⟩
  intro t ht r hr hrt y hy
  have hb := bracket_pos y
  have he : (-1/θ)* -θ = 1 := by field_simp
  have h₁ : (bracket y^(-1/θ))^(-θ) = bracket y := by
    rw [← Real.rpow_mul hb.le,he,Real.rpow_one]
  have h₂ : bracket y^(-1/θ) ≤ z := by
    have h' := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hz _) hy
      (show -1/θ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hθ.le)
    rwa [← Real.rpow_mul hz.le,mul_comm (-θ),he,Real.rpow_one] at h'
  exact hz' (show bracket y^(-1/θ) ∈ Ioc (0:ℝ) z from ⟨by positivity,h₂⟩)
    t ht r hr hrt y h₁.symm

theorem weighted_cap (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hT : 0 < T)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : Averages u κ ν₀ T X r₀)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, T-t ≤ r^ν₀/8 → ∀ y,
      (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨a,ha,θ,hθ,h⟩ := remote hl hb hk he hT hs hτ hw hj hε
  obtain ⟨Y,hY,hfar⟩ := h.far hθ
  obtain ⟨a',ha',hnear⟩ := vanishing hl hb hk he hT hs hτ hw hY.le
    (show 0 < ε/(Y^j)^3 by positivity)
  refine ⟨min a a',lt_min ha ha',?_⟩
  intro t ht r hr hrt y
  rcases le_total Y (bracket y) with hy|hy
  · exact hfar t ht r ⟨hr.1,hr.2.trans (min_le_left _ _)⟩ hrt y hy
  have h₀ := bracket_pos y
  have hf := hl.density t (hs.trans (hτ.le.trans ht.1))
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg h₀.le j)
    (Real.rpow_le_rpow h₀.le hy hj.le) 3
  refine (mul_le_mul h₁ (hnear t ht r ⟨hr.1,hr.2.trans (min_le_right _ _)⟩
    hrt y ((norm_le_bracket y).trans hy)) (CapMass.cap_nonneg hf _ _) (by positivity)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem all_balls (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hT : 0 < T)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : Averages u κ ν₀ T X r₀)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, T-t ≤ r^ν₀/8 → WindowMass.Small (u t) κ j ε r := by
  obtain ⟨a,ha,h⟩ := weighted_cap hl hb hk he hT hs hτ hw hj
    (show 0 < ε/(2*2^κ) by positivity)
  refine ⟨a/2,by positivity,?_⟩
  intro t ht r hr hrt y
  have hf := hl.density t (hs.trans (hτ.le.trans ht.1))
  have hr' := hr.1
  have h₂ : 0 < 2*r := by positivity
  have hy := bracket_pos y
  refine (mul_le_mul_of_nonneg_left (returned hf h₂ le_rfl y) (by positivity)).trans ?_
  rw [mul_left_comm]
  have h₁ : T-t ≤ (2*r)^ν₀/8 := hrt.trans (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hr'.le (by linarith) hb.exponent.1.le) (by norm_num))
  refine (mul_le_mul_of_nonneg_left (h _ ht _ ⟨h₂,by linarith [hr.2]⟩ h₁ y)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
  field_simp

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
