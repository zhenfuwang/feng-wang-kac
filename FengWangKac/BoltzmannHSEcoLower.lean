import FengWangKac.BoltzmannHSEcoNear

/-! # Lower bound for contact motion under local potential control -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
theorem Tilt.outer_integral (h₀ : Tilt n H) (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hr : 0 < r) (hL : 4 ≤ L) (hx : LocalPeak n r y f x)
    (he : κ = -(γ+ν₀)) (hp : Expected volume (CapMass.outer f x κ (L*r)) P) :
    r^ν₀ * -CapMass.drift b γ f x r (CapMass.localPairs x L r)ᶜ ≤
      128*CapMass.tailCost γ ν₀ G * P * (2*H*sample (CapMass.cap r) f x) := by
  have hi' := hf.integrable.indicator (show MeasurableSet (closedBall x r) from
    measurableSet_closedBall)
  have hj := ((secondary_int hi).indicator (local_meas x L r).compl).neg
  have h := integral_mono (hj.const_mul (r^ν₀))
    ((hi'.mul_prod hp.integrable).const_mul (CapMass.tailCost γ ν₀ G))
    (outer_test hf hb hγ hν hr hL he)
  simp only [Pi.neg_apply] at h
  rw [integral_const_mul,integral_neg,integral_indicator (local_meas _ _ _).compl,
    integral_const_mul,Measure.volume_eq_prod,integral_prod_mul,
    integral_indicator measurableSet_closedBall] at h
  have hc := h₀.paid hf hr hx (L := 1) ⟨le_rfl,by norm_num⟩
  rw [one_mul,one_pow,mul_one] at hc
  have hG := zero_le_one.trans hb.size
  have ht : 0 ≤ CapMass.tailCost γ ν₀ G := by unfold CapMass.tailCost; positivity
  have hH := h₀.size
  have hz := CapMass.cap_nonneg hf r x
  have hl := mul_le_mul hc hp.le (integral_nonneg (outer_nonneg hf x κ (L*r)))
    (by positivity)
  refine h.trans ((mul_le_mul_of_nonneg_left hl ht).trans_eq ?_)
  ring


def fee (γ ν₀ G H P : ℝ) :=
  CapMass.nearCost γ G * 4^6 * (2*H)^2 * P + 128 * CapMass.tailCost γ ν₀ G * P * (2*H)

theorem fee_nonneg (hγ : VerySoft γ) (hG : 0 ≤ G) (hH : 0 ≤ H) (hP : 0 ≤ P) (ν₀ : ℝ) :
    0 ≤ fee γ ν₀ G H P := by
  have hc := CapMass.nearCost_nonneg hγ hG
  unfold fee CapMass.tailCost
  positivity

theorem Tilt.lower (h₀ : Tilt n H) (hi : Integrable (CapMass.test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hr : 0 < r) (hx : LocalPeak n r y f x)
    (he : κ = -(γ+ν₀)) (hp : Expected volume (CapMass.outer f x κ (4*r)) P)
    (hs : sample (CapMass.cap r) f x ≤ P*r^κ) :
    r^ν₀ * -CapMass.motion b γ f x r ≤ fee γ ν₀ G H P * sample (CapMass.cap r) f x := by
  have hk := CapMass.nearCost_nonneg hγ (zero_le_one.trans hb.size)
  have hh := (div_le_iff₀ (Real.rpow_pos_of_pos hr κ)).mpr hs
  have h₁ := (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
    (h₀.local_bound hi hf hb hγ hx hr le_rfl le_rfl)) (Real.rpow_nonneg hr.le ν₀))
  have h₂ := h₀.outer_integral hi hf hb hγ hν hr (le_refl 4) hx he hp
  rw [split_motion hi 4,neg_add,mul_add,fee,add_mul]
  refine add_le_add (h₁.trans ?_) (h₂.trans_eq (by ring))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ CapMass.nearCost γ G * 4^6 * (2*H)^2))
    (CapMass.cap_nonneg hf r x))
  rw [he,Real.rpow_neg hr.le,Real.rpow_add hr,div_inv_eq_mul]
  ring

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
