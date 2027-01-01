import FengWangKac.BoltzmannAdaptiveStrip

/-! # Maximum contraction from a coarser ball bound -/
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

theorem watch (hm : Growth f κ M (R*r)) (hp : M ≤ P) (hr : 0 < r) (hR : 1 ≤ R)
    (hQ : 1 ≤ Q) (hn : 1 ≤ n)
    (hh : maximum n (Q*(R*r)) (R*r) y f ≤ 2*(ε*(R*r)^κ)) (hx : ‖x-y‖ ≤ Q*(R*r)) :
    Watch f x r R Q (localSize n ε R κ*r^κ) (remoteSize P R κ*r^κ) := by
  have hR' := zero_lt_one.trans_le hR
  have hq := zero_lt_one.trans_le hQ
  have ha := mul_pos hR' hr
  constructor
  · intro z hz
    have h₁ : ‖z-y‖ ≤ 5*(Q*(R*r)) := by
      linarith [norm_sub_le_norm_sub_add_norm_sub z x y,
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hR) hq.le]
    refine (cap_bound hm.density ha hn z).trans ((compare_shadow hm.density ha hQ hn h₁).trans ?_)
    refine (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 52^n)).trans_eq ?_
    rw [localSize,Real.mul_rpow hR'.le hr.le]
    ring
  intro z
  rw [remoteSize,mul_assoc,← Real.mul_rpow hR'.le hr.le]
  exact (hm.cap ha z).trans (mul_le_mul_of_nonneg_right hp (by positivity))

theorem contract (hm : Growth f κ M (R*r)) (hp : M ≤ P) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H) (hn : 3 ≤ n)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ l ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) (hF : CapMass.LowerBall f c₀)
    (hB : ‖x-y‖ ≤ Q*(R*(R*r)) → pressure f (R*r) κ x ≤ P)
    (hh : maximum n (Q*(R*r)) (R*r) y f ≤ 2*(ε*(R*r)^κ))
    (hx : Peak n (Q*r) r y f x) (hz : ε*r^κ ≤ focused n (Q*r) r y f x) :
    CapMass.motion b γ f x r ≤
      -speed (rate c₀ l ν₀ Y) K ν₀ r * sample (CapMass.cap r) f x := by
  have hf := hm.density
  have hG := hw.geometry
  have hk' : 0 < κ := by linarith
  have hq' := zero_lt_one.trans_le hG.wide
  have hl := hw.position hf hr (hm.envelope hr hG.radius hp x) hz
  have ho := watch hm hp hr hG.radius hG.wide (by omega) hh hl
  have hY : 1+‖x‖ ≤ Y := by
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel] at ht
    linarith
  have h₁ := hB (hl.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hG.radius) hr.le) hG.radius) hq'.le))
  have h₂ := local_motion ho hi hf hb hg hν hγ hk' he hc hF h₁ hG hr hu hY hx hs h₀
  exact above_level hr (zero_lt_one.trans_le hG.band)
    (rate_pos hc hb.lower_pos hG.base _) (hz.trans (focused_le hf (mul_pos hq' hr) _ _ _ _))
    hw.errors h₂

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
