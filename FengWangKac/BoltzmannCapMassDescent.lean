import FengWangKac.BoltzmannCapMassGrowth

/-! # A uniform bound for decreasing peak masses above a chosen radius -/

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

def rate (γ ν₀ G K m κ : ℝ) :=
  nearCost γ G * 4^6 * K + 128*tailCost γ ν₀ G * budget K m κ

theorem rate_nonneg (hγ : VerySoft γ) (hG : 0 ≤ G) (hK : 1 ≤ K) (hm : κ < m)
    (ν₀ : ℝ) : 0 ≤ rate γ ν₀ G K m κ :=
  add_nonneg (mul_nonneg (mul_nonneg (nearCost_nonneg hγ hG) (by positivity))
    (zero_le_one.trans hK)) (mul_nonneg (by unfold tailCost; positivity)
      (budget_pos hK hm).le)

theorem descent (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ)
    (hν : ν₀ ∈ Ioo (0:ℝ) 1) (he : κ = -(γ+ν₀)) (hκ : 0 < κ)
    (hm : κ < m) (hK : 1 ≤ K) (ha : 0 < a) (har : a ≤ r) (hu : r ≤ 1)
    (hx : AtPeak f r x) (h : Growth f a K m) :
    -motion b γ f x r ≤ (rate γ ν₀ G K m κ * (K*r^m))/a^ν₀ := by
  have hr := ha.trans_le har
  have hG := zero_le_one.trans hb.size
  have hk := nearCost_nonneg hγ hG
  have hp := h.exterior hf hK hκ hm ha (har.trans hu) (show a ≤ 4*r by linarith) x
  have hh := hx.eq.symm.trans_le (h r hr har hu)
  have hl : sample (cap r) f x / r^κ ≤ K :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hr κ)).mpr
      (hh.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hu hm.le) (zero_le_one.trans hK)))
  have h₁ := (mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.rpow_nonneg hr.le ν₀)).trans
    ((scaled_local hi hf hb hγ hr (le_refl 4) hx he).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
        (show 0 ≤ nearCost γ G * 4^6 by positivity)) (cap_nonneg hf r x)))
  have h₂ := outer_integral hi hf hb hγ hν.2 hr (le_refl 4) hx he hp
  have h₃ : r^ν₀ * -motion b γ f x r ≤ rate γ ν₀ G K m κ * sample (cap r) f x := by
    rw [split_motion hi 4,neg_add,mul_add,rate,add_mul]
    exact add_le_add h₁ h₂
  have ht := rate_nonneg hγ hG hK hm ν₀
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (mul_nonneg ht ((cap_nonneg hf r x).trans hh)) (Real.rpow_pos_of_pos ha ν₀)
    (Real.rpow_le_rpow ha.le har hν.1.le))
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hr ν₀),mul_comm]
  exact h₃.trans (mul_le_mul_of_nonneg_left hh ht)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
