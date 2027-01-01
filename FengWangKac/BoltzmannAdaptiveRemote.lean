import FengWangKac.BoltzmannAdaptiveControl
import FengWangKac.BoltzmannAdaptiveStart

/-! # High velocity decay with any prescribed polynomial weight -/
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

def Remote (u : ℝ → Velocity → ℝ) (κ ν₀ j ε τ T a θ : ℝ) :=
  ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ t ∈ Icc τ T, ∀ r ∈ Ioc (0:ℝ) a, T-t ≤ r^ν₀/8 →
    ∀ y, bracket y = ρ^(-θ) → (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ

theorem remote (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hT : 0 < T)
    (hs : 0 ≤ s) (hτ : s < τ) (hw : Averages u κ ν₀ T X r₀)
    (hj : 0 < j) (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∃ θ > (0:ℝ), Remote u κ ν₀ j ε τ T a θ := by
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hu : κ < 3 := by linarith [S.soft.1]
  have hk' : 0 < κ := by linarith
  obtain ⟨η,hη,hcontrol⟩ := hw.control hl hb hk he hT
  obtain ⟨γ₁,hγ₁,hγ₁'⟩ := exists_between hu
  obtain ⟨w₀⟩ := indices (show γ₁ ∈ Ico (2:ℝ) 3 from ⟨hk.trans hγ₁.le,hγ₁'⟩) hν
  obtain ⟨μ,hμ⟩ := loss w₀ hγ₁ hν
  obtain ⟨θ,hθ,h₁,h₂⟩ := margin hμ hη hj
  obtain ⟨G,hg⟩ := LocalMass.charges hb hν'
  obtain ⟨c₀,hc,hF⟩ := CapMass.positive_ball hl hb
  obtain ⟨H,h₀⟩ := tilt w₀.n
  obtain ⟨C,hslope⟩ := slope_exists w₀.n
  obtain ⟨M,hM,hm⟩ := hw.cone hl hb hν' hu.le he hT
  obtain ⟨τ₀,B₀,hτ₀,hb₀,hwin⟩ := window hl hb hg hν' hk hu.le he hM hm
  let Δ := min (min τ₀ (1/8)) (τ-s)
  have hΔ : 0 < Δ := lt_min (lt_min hτ₀ (by norm_num)) (sub_pos.mpr hτ)
  have hΔ' : Δ ≤ 1/8 := (min_le_left _ _).trans (min_le_right _ _)
  have hwin' : Window u κ ν₀ Δ B₀ T := by
    intro t₀ t₁ ha' hb' r hr hc' ht
    exact hwin t₀ t₁ ha' hb' r hr hc' (ht.trans
      (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)))
  refine ⟨1,one_pos,θ,hθ.growth,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,weight h₁ hε,weight h₂ hε,
    hcontrol.rescale hη hμ.positive,base hl hk' hθ.growth w₀.m (w₀.q+3),
    hθ.family hc hb.lower_pos hΔ hM hb₀ S.soft hg.size h₀.size C] with ρ hρ hv hv' hB hb' hp'
  obtain ⟨P',δ,α,hbounds,hparams⟩ := hp'
  intro t ht r hr hrt y hy
  have ht' := hs.trans (hτ.le.trans ht.1)
  have hρ' := hρ.1
  have hY : 2+‖y‖ ≤ 3*ρ^(-θ) := by linarith [norm_le_bracket y,bracket_ge_one y]
  rw [hy]
  have h₃ : s+Δ ≤ t := by linarith [show Δ ≤ τ-s from min_le_right _ _,ht.1]
  have hn := Real.rpow_nonneg hr.1.le κ
  rcases le_or_gt (sample (CapMass.cap r) (u t) y) (ρ^(μ/η)*r^κ) with h|h
  · refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv hn
  have h₄ := start hl hb hg hk he hc hslope h₀ w₀.index hparams hF hs h₃ ht.2
    hm hM hbounds hwin' hb₀ hΔ' hrt (Real.rpow_pos_of_pos hρ' _) (CriticalBand.width hρ _) hY
    (hb' t ht' y hy) hr
    (hB t ⟨ht',ht.2⟩ r hr.1 hrt y h)
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv' hn

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
