import FengWangKac.BoltzmannAdaptiveCone

/-! # Two-sided comparison using only the mass bound at the observation radius -/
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

open CapMass

theorem upper_far (hg : Charges b ν₀ G) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hm : Growth f κ K r) (hs : Slope n C)
    (hr : 0 < r) (hQ : 512 ≤ Q) (hx : Peak n (Q*r) r y f x)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * CapMass.drift b γ f x r (localPairs x 32 r)ᶜ ≤
      fee G 2 32 Q (C*K) K K ν₀ * r^κ * pressure f r κ x := by
  have hf := hm.density
  have h₁ := potential_int hf (show 0 < 32*r by positivity) (show γ+ν₀ ≤ 0 by linarith) x
  have h₂ := outer_int hi
  have h₃ := (hm.watch hr x Q).allowance (A := 2) hf hr le_rfl le_rfl (by linarith) hx hs
  rw [← mul_assoc C] at h₃
  have h₄ : 0 ≤ fee G 2 32 Q (C*K) K K ν₀ * r^κ := by
    convert h₃.fee_nonneg hg.size le_rfl (by norm_num : (16:ℝ)*2 ≤ 32) ν₀ using 1
    unfold fee
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (exterior hf hk hr (by linarith : r ≤ 32*r) x).le h₄)
  rw [far_eq hi 32]
  unfold CapMass.test
  rw [Frozen.outer_eq hi, ← outer_eq he,← integral_const_mul,← integral_const_mul]
  refine integral_mono_ae (h₂.integrableOn.const_mul _) (h₁.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hd
  rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hd
  exact unreserved hg hν hγ hf hr h₃ le_rfl (by norm_num) hd.le

theorem absolute (hg : Charges b ν₀ G) (hν : ν₀ ∈ Ioo (0:ℝ) 1) (hγ : VerySoft γ)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hm : Growth f κ K r) (hs : Slope n C) (h₀ : Tilt n H)
    (hr : 0 < r) (hQ : 512 ≤ Q) (hx : Peak n (Q*r) r y f x)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * |CapMass.motion b γ f x r| ≤
      variation γ ν₀ G H C K Q * r^κ * (1 + pressure f r κ x) := by
  have hn := (hm.watch hr x Q).near hi hm.density hg hγ h₀ hr
    (by norm_num : (4:ℝ) ≤ 32) le_rfl (by linarith) hx
  have hu := upper_far hg hν.1 hγ hk he hm hs hr hQ hx hi
  have hl := lower hγ hg hν.2 hm.density hk he h₀ hr
    (le_mul_of_one_le_left hr.le (by linarith)) hx hi
  have h₁ : r^ν₀*r^γ*r^κ = 1 := by
    rw [← Real.rpow_add hr,← Real.rpow_add hr,show ν₀+γ+κ = 0 by linarith,Real.rpow_zero]
  have h₂ : r^ν₀ * CapMass.drift b γ f x r (localPairs x 32 r) ≤
      nearCharge γ G H 32 K*r^κ := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hn) (Real.rpow_nonneg hr.le _)).trans_eq ?_
    calc
      _ = nearCharge γ G H 32 K*r^κ*(r^ν₀*r^γ*r^κ) := by unfold nearCharge; ring
      _ = _ := by rw [h₁,mul_one]
  have h₃ := nearCharge_nn hγ hg.size H 32 K
  have h₄ := Kato.fee_nonneg hγ (zero_le_one.trans hg.size)
    (zero_le_one.trans h₀.size) zero_le_one ν₀
  have h₅ := hm.pos
  have h₆ := pressure_nn hm.density r κ x
  have h₇ := variation_nn hγ hg.size h₀.size hm.bound ν₀ C Q
  have hl' := hl.trans (mul_le_mul_of_nonneg_left (hm.cap hr x) (mul_nonneg h₄ h₆))
  have h₈ : Kato.fee γ ν₀ G H 1*K ≤ variation γ ν₀ G H C K Q :=
    le_add_of_nonneg_left (add_nonneg h₃ (abs_nonneg _))
  have h₉ : nearCharge γ G H 32 K ≤ variation γ ν₀ G H C K Q :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have h₁₀ : fee G 2 32 Q (C*K) K K ν₀ ≤ variation γ ν₀ G H C K Q :=
    (le_abs_self _).trans ((le_add_of_nonneg_left h₃).trans (le_add_of_nonneg_right (by positivity)))
  rw [← abs_of_pos (Real.rpow_pos_of_pos hr ν₀),← abs_mul,abs_le]
  constructor
  · linarith only [hl',mul_le_mul_of_nonneg_right h₈
      (mul_nonneg (Real.rpow_nonneg hr.le κ) h₆),mul_nonneg h₇ (Real.rpow_nonneg hr.le κ)]
  rw [split_motion hi 32,mul_add]
  linarith only [hu,h₂,mul_le_mul_of_nonneg_right h₉ (Real.rpow_nonneg hr.le κ),
    mul_le_mul_of_nonneg_right h₁₀ (mul_nonneg (Real.rpow_nonneg hr.le κ) h₆)]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
