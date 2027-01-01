import FengWangKac.BoltzmannAdaptiveSeed

/-! # Propagation of a cap estimate from a coarser parabolic interval -/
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

theorem Seed.advance (h : Seed u κ ν₀ T (cost γ ν₀ κ G H C) a₀ K ρ m)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hr : r ∈ Ioc 0 a₀) (ht : t ≤ T) (ht' : T-t ≤ (m*r)^ν₀/4)
    (hm : ∀ z ∈ Icc (t-ρ*r^ν₀) t, Growth (u z) κ (16*K) r)
    (y : Velocity) : sample (CapMass.cap r) (u t) y ≤ K*r^κ := by
  have hr₀ := hr.1
  have hK := zero_lt_one.trans_le h.height
  have hp := h.pos
  have hm₀ := h.scale.1
  have h₀ : T-(m*r)^ν₀ ≤ t-ρ*r^ν₀ := by
    rw [Real.mul_rpow hm₀.le hr₀.le] at ht' ⊢
    linarith only [ht',mul_le_mul_of_nonneg_right h.small (Real.rpow_nonneg hr₀.le ν₀),
      mul_pos (Real.rpow_pos_of_pos hm₀ ν₀) (Real.rpow_pos_of_pos hr₀ ν₀)]
  have h₁ : 0 ≤ t-ρ*r^ν₀ := (sub_nonneg.mpr
    ((Real.rpow_le_rpow (mul_pos hm₀ hr₀).le
      ((mul_le_of_le_one_left hr₀.le h.scale.2).trans hr.2) hb.exponent.1.le).trans h.time)).trans h₀
  have h₂ : t-ρ*r^ν₀ < t := sub_lt_self _ (by positivity)
  obtain ⟨s,hs,hs'⟩ := low hl h₁ h₂ (show 0 < (m*r)^(κ-3) by positivity)
    (h.excess r hr t h₀ ht) (B := K/4*r^κ) (by
      rw [sub_sub_cancel]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (by linarith) (by positivity))
        (by positivity))
  have hs₀ := h₁.trans hs.1
  obtain ⟨Q,hQ,hP⟩ := Adaptive.width hb.exponent.1 κ r
  have ha := mul_pos (show 0 < Q by linarith) hr₀
  have h₃ := increment hl hb hg hν hu he hs₀ hs.2
    (fun z hz => hm z ⟨hs.1.trans hz.1,hz.2⟩) hC hH hn hQ hP hr₀ (hr.2.trans h.unit) y
  have h₄ := remote_bound (hl.density _ hs₀) ha hr₀ hn y
    (small_level (hl.density _ hs₀) hm₀ hr₀ h.volume hs')
  have hU := cost_pos S.soft hb.exponent.1 hg.size hC.size H κ
  have h₅ : cost γ ν₀ κ G H C*(16*K)^2*r^κ/r^ν₀*(t-s) ≤ K/2*r^κ := by
    refine (mul_le_mul_of_nonneg_left (show t-s ≤ ρ*r^ν₀ by linarith [hs.1])
      (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h.delay
      (Real.rpow_nonneg hr₀.le κ))
    field_simp
  refine (centered (hl.density t (hs₀.trans hs.2)) ha hr₀ hn y).trans (h₃.trans ?_)
  exact (add_le_add h₄ h₅).trans_eq (by ring)

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
