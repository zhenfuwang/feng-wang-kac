import FengWangKac.BoltzmannAdaptiveDilation
import FengWangKac.BoltzmannAdaptivePoint

/-! # Interior decay from bounded pressure in the terminal cone -/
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

theorem interior (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hs : 0 ≤ s) (hτ : s < τ)
    (hm : Cone u κ ν₀ T M) (hM : 1 ≤ M)
    (hB : 0 ≤ B) (hX : 0 ≤ X) (he₀ : 0 < ε₀) :
    ∃ a > (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a,
      T-t ≤ r^ν₀/8 → ∀ y, ‖y‖ ≤ X → pressure (u t) r κ y ≤ B →
        sample (CapMass.cap r) (u t) y ≤ ε₀*r^κ := by
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ < 3 := by linarith [S.soft.1]
  obtain ⟨γ₁,hγ₁,hγ₁'⟩ := exists_between hu
  obtain ⟨w₀⟩ := indices (show γ₁ ∈ Ico (2:ℝ) 3 from ⟨hk.trans hγ₁.le,hγ₁'⟩) hν
  obtain ⟨μ,hμ⟩ := loss w₀ hγ₁ hν
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν'
  obtain ⟨c₀,hc,hF⟩ := CapMass.positive_ball hl hb
  obtain ⟨H,h₀⟩ := tilt w₀.n
  obtain ⟨C,hslope⟩ := slope_exists w₀.n
  obtain ⟨τ₀,B₀,hτ₀,hb₀,hwin⟩ := window hl hb hg hν' hk hu.le he hM hm
  let Δ := min (min τ₀ (1/8)) (τ-s)
  have hΔ : 0 < Δ := lt_min (lt_min hτ₀ (by norm_num)) (sub_pos.mpr hτ)
  have hΔ' : Δ ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hwin' : Window u κ ν₀ Δ B₀ T := by
    intro t₀ t₁ ha hb' r hr hc' ht
    exact hwin t₀ t₁ ha hb' r hr hc' (ht.trans
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)))
  have hY : 1 ≤ 2+X := by linarith
  have h₁ := rate_pos hc hb.lower_pos hY ν₀
  obtain ⟨ε,hε,R,K,A,L,Q,P,δ,α,hbounds,hw⟩ := hμ.parameters hY h₁ hΔ hM hB hb₀ S.soft
    hg.size h₀.size (show 0 < ε₀/4^κ by positivity) C c₀
  have hR : 2 ≤ R := by linarith [hw.geometry.enlarge,
    one_le_mul_of_one_le_of_one_le hY hw.geometry.band]
  obtain ⟨r₀,hr₀,hr⟩ := hw.small_scale hν hbounds.positive
    (hbounds.duration.trans (min_le_right _ _))
  obtain ⟨a,ha,h⟩ := radius_threshold hk hu.le hR hw.geometry.wide w₀.index hw.positive hr₀ B
  refine ⟨a,ha,fun t ht r hr' hrt y hy hB' => ?_⟩
  have hst : PointStep (u t) y w₀.n κ B ε Q R r₀ r := by
    intro z hz hz₀
    obtain ⟨hu',hq,ht'⟩ := hr z hz
    exact step hl hb hg hν' hk he hc hslope h₀ w₀.index hw hz.1 hu' hq (by linarith)
      hF hs (by linarith [ht.1]) ht.2 hm hM hbounds hwin' hb₀ hΔ' (hrt.trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr'.1.le hz₀ hν.le) (by norm_num)))
  refine (h _ _ (hl.density _ (hs.trans (hτ.le.trans ht.1))) r hr' hst hB').trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr'.1.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hε)
    (Real.rpow_nonneg hr'.1.le _)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
