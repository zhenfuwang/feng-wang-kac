import FengWangKac.BoltzmannMorreyCoefficient
import FengWangKac.BoltzmannMorreyScale

/-! # Absorbing the singular loss at a maximum with small critical mass -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Morrey

theorem compress (hν : 0 < ν₀) (he : γ + κ = -ν₀)
    (hX : 1 ≤ X) (hε : 0 < ε) (hr : 0 < r) (he' : M*r^3 = d/X^3*r^κ) :
    M*r^γ * (r^3 * price γ) + shells κ ν₀ * (ε/X^6) * r^(-ν₀) ≤
      (d*price γ + shells κ ν₀*ε) * r^(-ν₀) / X^3 := by
  have hx : 0 < X := zero_lt_one.trans_le hX
  have hs := shells_pos κ hν
  have hpow : X^3 ≤ X^6 := pow_le_pow_right₀ hX (by decide)
  have hi := div_le_div_of_nonneg_left hε.le (by positivity) hpow
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hs.le)
    (by positivity : 0 ≤ r^(-ν₀)))).trans_eq ?_
  rw [show M*r^γ * (r^3 * price γ) = (M*r^3) * r^γ * price γ by ring,he',
    mul_assoc (d/X^3),← Real.rpow_add hr,add_comm κ γ,he]
  ring

theorem absorb {Q : ℝ} (hM : 0 < M) (hX : 0 < X)
    (hb : 0 < B) (hZ : 0 < Z) (hc : 4*B*U ≤ K*L)
    (hl : Y ≤ U*Z/X^3 + A)
    (hq : 2*Q ≤ 4*(M*Y)*B - (K*Z)*(L*M/X^3)) : Q ≤ (2*A*B)*M := by
  have hi := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 4*M*B)
  have hj := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ M*Z/X^3)
  simp only [div_eq_mul_inv] at hi hj hq
  linarith only [hi,hj,hq]

theorem peak (h : Cuts K B R U) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun v => f v^3) B)
    (hκ : κ ≤ 3) (he : γ + κ = -ν₀)
    (hε : 0 < ε) (hp : 64*R*span R^3*ε ≤ d)
    (hc : 4*b.betaTwo*(d*price γ + shells κ ν₀*ε) ≤ bandCost l 1 ν₀*damping R)
    (hs : 0 < s₀) (hl : ∀ t, 0 < t → t ≤ s₀ → mass v t f ≤ ε/bracket v^6 * t^κ)
    (hr : 0 < r) (ha : span R * bracket v * r ≤ s₀) (hd : 2*r ≤ π/2)
    (hscale : f v*r^3 = d/bracket v^3*r^κ) :
    softQ b γ f v ≤ (2*(s₀/2)^γ*b.betaTwo)*f v := by
  have hx := bracket_pos v
  have hX := bracket_ge_one v
  have ht := lt_of_lt_of_le zero_lt_one (span_one h.radius)
  have hh := small hκ h.radius hX hε hp hr hscale (hl _ (by positivity) ha)
  have hq := collision h hγ hb hf hm hk hB hr hh hd
  have hi := loss_estimate hγ he hb.exponent.1 hf.density hf.continuous hs (by positivity) hl hr hm
  have hj := hi.trans (add_le_add (compress hb.exponent.1 he hX hε hr hscale) le_rfl)
  exact absorb (hf.density.pos v) hx b.second_pos (by positivity) hc hj hq

end Morrey
end Continuation
end FengWangKac.Boltzmann
