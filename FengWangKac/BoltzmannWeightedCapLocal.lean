import FengWangKac.BoltzmannWeightedCapChoice

/-! # Localized transfer from weighted increments to the angular cap -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

open Two (variance)

theorem local_charge (hf : PositiveDensity f)
    (hρ : 0 ≤ ρ) (hq : 1 ≤ ρ * PowerWeight.weight j₀ (atDirection S d).1)
    (ht : 0 < t) (hδ : 0 < δ)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ))
    (h : e ∈ HSL.cap d δ) :
    charge f S (reference j₀ f (atDirection S d)) v₀ s t δ e ≤
      4 * (4 * sectionAt (scaled j₀ ρ f) S (e,d) + rest f S v₀ s t δ e) := by
  have hc : d ∈ HSL.cap e δ := by
    change ‖(d:Velocity)-(e:Velocity)‖ ≤ δ
    rw [norm_sub_rev]
    exact h
  have he : (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ) :=
    mem_closedBall.mpr ((cap_transfer S hc v₀ hd).trans_eq (by ring))
  have h' : e ∈ {e | (atDirection S e).1 ∈ closedBall v₀ ((1+(S.2:ℝ))*δ)} := he
  have hc₀ : Nested.cost f S v₀ ((1+(S.2:ℝ))*δ) (δ^2/t^6) e =
      product f f (atDirection S e) * (1/(δ^2/t^6*(S.2:ℝ)^2)) :=
    indicator_of_mem h' _
  rw [rest,twoWide,indicator_of_mem h',hc₀]
  simp only [twoRaw,charge,payment,likelihood,variance,sectionAt,scaled,PowerWeight.Retained.cost,
    eventOf,before,after,outgoing_atDirection]
  have hp := (product_pos hf (atDirection S e)).le
  have hh := mul_le_mul_of_nonneg_left (reference_bound j₀ f (atDirection S e)
    (atDirection S d) hρ hq) hp
  unfold parallel at hh
  linarith only [hh,small_nonneg (s := s) hf S v₀ ht hδ e,
    mul_nonneg hp (mul_nonneg (sq_nonneg δ)
      (sq_nonneg ‖logGradient f (atDirection S e).1‖)),
    mul_nonneg hp (sq_nonneg ‖logGradient f (atDirection S e).2‖),
    mul_nonneg hp (by positivity : 0 ≤ 1/(δ^2/t^6*(S.2:ℝ)^2))]

theorem split (hf : LogSlice f c C a A L)
    (hρ : 0 ≤ ρ) (hq : 1 ≤ ρ * PowerWeight.weight j₀ (atDirection S d).1)
    (ht : 0 < t) (hδ : 0 < δ)
    (hd : (atDirection S d).1 ∈ closedBall v₀ ((1+(S.2:ℝ)/2)*δ)) :
    onCap δ (lift (charge f S (reference j₀ f (atDirection S d)) v₀ s t δ)) d ≤
      ENNReal.ofReal 4 * (ENNReal.ofReal 4 * onCap δ (sectionAt (scaled j₀ ρ f) S) d +
      onCap δ (lift (rest f S v₀ s t δ)) d) := by
  have hr : Measurable (fun e => ENNReal.ofReal (lift (rest f S v₀ s t δ) (e,d))) :=
    (rest_meas hf S v₀ s t δ).ennreal_ofReal
  unfold onCap
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_add_right _ hr,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_restrict_mem (HSL.cap_meas d δ)).mono fun e he => ?_)
  refine (ENNReal.ofReal_le_ofReal (local_charge j₀ (s := s) hf.density hρ hq ht hδ hd he)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  apply mul_le_mul_left'
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  exact ENNReal.ofReal_add_le

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
