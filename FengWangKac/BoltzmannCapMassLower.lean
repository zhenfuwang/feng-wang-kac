import FengWangKac.BoltzmannCapMassExterior

/-! # A backward differential inequality at a local mass maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def decay (γ ν₀ G P : ℝ) :=
  nearCost γ G * 4^6 + 128*tailCost γ ν₀ G * P

theorem decay_nonneg (hγ : VerySoft γ) (hG : 0 ≤ G) (hP : 0 ≤ P) (ν₀ : ℝ) :
    0 ≤ decay γ ν₀ G P :=
  add_nonneg (mul_nonneg (nearCost_nonneg hγ hG) (by positivity))
    (by unfold tailCost; positivity)

theorem scaled_local (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ)
    (hr : 0 < r) (hL : 4 ≤ L) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) :
    r^ν₀ * |drift b γ f x r (localPairs x L r)| ≤
      nearCost γ G * L^6 * (sample (cap r) f x / r^κ) * sample (cap r) f x := by
  refine (mul_le_mul_of_nonneg_left (local_bound hi hf hb hγ hx hr hL)
    (Real.rpow_nonneg hr.le ν₀)).trans_eq ?_
  rw [he,Real.rpow_neg hr.le,Real.rpow_add hr,div_inv_eq_mul]
  ring

/-- An estimate using the mass at the current scale and the potential
outside four times that scale. No smaller-scale growth bound is needed. -/
theorem lower (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hr : 0 < r) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) (hp : Expected volume (outer f x κ (4*r)) P)
    (hs : sample (cap r) f x ≤ r^κ) :
    r^ν₀ * -motion b γ f x r ≤ decay γ ν₀ G P * sample (cap r) f x := by
  have hk := nearCost_nonneg hγ (zero_le_one.trans hb.size)
  have hh := mul_le_of_le_one_right (show 0 ≤ nearCost γ G * 4^6 by positivity)
    ((div_le_one (Real.rpow_pos_of_pos hr κ)).mpr hs)
  have h₁ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.rpow_nonneg hr.le ν₀)).trans
    ((scaled_local hi hf hb hγ hr (le_refl 4) hx he).trans
      (mul_le_mul_of_nonneg_right hh (cap_nonneg hf r x)))
  have h₂ := outer_integral hi hf hb hγ hν hr (le_refl 4) hx he hp
  rw [split_motion hi 4,neg_add,mul_add,decay,add_mul]
  exact add_le_add h₁ h₂

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
