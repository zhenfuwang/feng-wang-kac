import FengWangKac.BoltzmannAdaptiveDescend
import FengWangKac.BoltzmannAdaptiveDilation

/-! # An initial bound for the remote descent in a terminal cone -/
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

theorem start (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hc : 0 < c₀)
    (hslope : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hF : ∀ t ≥ 0, CapMass.LowerBall (u t) c₀)
    (hs : 0 ≤ s) (ht : s+τ ≤ t) (hT : t ≤ T)
    (hm : Cone u κ ν₀ T M) (hM : 1 ≤ M)
    (hbounds : LocalBounds κ ν₀ γ G H M B τ B₀ P δ Q R α)
    (hwin : Window u κ ν₀ τ B₀ T) (hb₀ : 1 ≤ B₀)
    (hδ : τ ≤ 1/8) (ht' : T-t ≤ r^ν₀/8)
    (hr₀ : 0 < r₀) (hq : Q*(R*(R*r₀)) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hbase : Base (u t) κ ε r₀ y) (hr : r ∈ Ioc (0:ℝ) 1) (hB : pressure (u t) r κ y ≤ B) :
    sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  have hν := hb.exponent.1
  have hν' : ν₀ < 1 := by linarith [S.soft.1]
  have hR := hw.geometry.radius
  have hQ := hw.geometry.wide
  have hq' := zero_lt_one.trans_le hQ
  have hR' := zero_lt_one.trans_le hR
  have hd := hbounds.positive
  have hd' := hbounds.duration
  have hst : PointStep (u t) y n κ B ε Q R r₀ r := by
    intro z hz hzr
    have hz' := hz.1
    have h₁ := le_mul_of_one_le_left hr₀.le hR
    have h₂ := (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hz.2.trans h₁) hR'.le) hq'.le).trans hq
    have h₃ : 16*L*z ≤ 1 := (mul_le_mul_of_nonneg_right hw.geometry.shift hz'.le).trans
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hz'.le hR) hq'.le).trans h₂)
    have h₄ := (le_mul_of_one_le_left (mul_pos hR' hz').le hQ).trans h₂
    have h₅ := (mul_le_of_le_one_right hd.le
      (Real.rpow_le_one (mul_pos hR' hz').le h₄ hν.le)).trans hd'
    exact step hl hb hg hν' hk he hc hslope h₀ hn hw hz' h₃ h₂ hy
      hF hs (by linarith) hT hm hM hbounds hwin hb₀ hδ (ht'.trans
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.1.le hzr hν.le) (by norm_num)))
  exact hst.descend (hm r hr.1 t ⟨by linarith,hT⟩ (by
    linarith only [ht',Real.rpow_nonneg hr.1.le ν₀])) hw (by omega) (by linarith)
    hbounds.mass hr₀ hq hbase hr hB

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
