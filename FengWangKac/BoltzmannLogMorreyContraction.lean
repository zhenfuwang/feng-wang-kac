import FengWangKac.BoltzmannLogMorreyMotion

/-! # Local comparison from cap bounds on the larger ball at the same time -/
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

theorem contraction_at (hf : Density f) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hν : ν₀ < 1) (hk : 2 ≤ κ) (he : κ = -(γ+ν₀))
    (hc : 0 < c₀) (hs : Slope n C) (h₀ : Tilt n H)
    (hw : Parameters n κ ν₀ (CapMass.nearCost γ G) H C G c₀ P Y δ
      (rate c₀ (l/2) ν₀ Y) ε R K A L Q)
    (hr : 0 < r) (hu : 16*L*r ≤ 1) (hq : Q*(R*r) ≤ 1) (hy : 2+‖y‖ ≤ Y)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) (hF : Reservoir f c₀)
    (hB : Budget f (R*r) κ P)
    (hh : ∀ z, ‖z-y‖ ≤ 5*(Q*(R*r)) → sample (CapMass.cap (R*r)) f z ≤ 2*ε*(R*r)^κ)
    (hx : Peak n (Q*r) r y f x) (hz : ε*r^κ ≤ focused n (Q*r) r y f x) :
    CapMass.motion b γ f x r ≤
      -speed (rate c₀ (l/2) ν₀ Y) K ν₀ r * sample (CapMass.cap r) f x := by
  have hG := hw.geometry
  have hk' : 0 < κ := by linarith
  have hq' := zero_lt_one.trans_le hG.wide
  have hl := hw.position hf hr (watch_remote hf hr hG.radius hk' hB x) hz
  have hR := zero_lt_one.trans_le hG.radius
  have ho : Watch f x r R Q (localSize n ε R κ*r^κ) (remoteSize P R κ*r^κ) := by
    constructor
    · intro z hz
      have hy' : ‖z-y‖ ≤ 5*(Q*(R*r)) := by
        linarith [norm_sub_le_norm_sub_add_norm_sub z x y,
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hG.radius) hq'.le]
      have hε := hw.positive
      refine (hh z hy').trans ?_
      rw [localSize,Real.mul_rpow hR.le hr.le]
      have hi' := one_le_pow₀ (n := n) (by norm_num : (1:ℝ) ≤ 52)
      linarith only [mul_le_mul_of_nonneg_right hi' (show 0 ≤ ε*(R^κ*r^κ) by positivity)]
    intro z
    rw [remoteSize,mul_assoc,← Real.mul_rpow hR.le hr.le]
    exact hB.cap hf hk' (mul_pos hR hr) le_rfl z
  have hY : 1+‖x‖ ≤ Y := by
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel] at ht
    linarith
  have hm := both_parts ho hi hf hb hg hν hγ hk' he hc hF hB hG hr hu hY hx hs h₀
  exact above_level hr (zero_lt_one.trans_le hG.band)
    (rate_pos hc (half_pos hb.lower_pos) hG.base _) (hz.trans (focused_le hf (mul_pos hq' hr) _ _ _ _))
    hw.errors hm

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
