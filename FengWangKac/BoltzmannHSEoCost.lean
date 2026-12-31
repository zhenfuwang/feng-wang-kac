import FengWangKac.BoltzmannHSEoScales
import FengWangKac.BoltzmannHSEoTrade

/-! # Dissipation-dependent upper costs for moderate velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {j : ℝ}

def lossCost (ν σ P : ℝ) := 2 + Morrey.shells (2+ν) σ * P

theorem lossCost_pos (hσ : 0 < σ) (hP : 0 < P) (ν : ℝ) :
    0 < lossCost ν σ P := by
  have := Morrey.shells_pos (2+ν) hσ
  unfold lossCost
  positivity

theorem moderate_cost (H : Scales γ₀ ν₀ σ k p q j α)
    (hγ : VerySoft γ) (he : γ₀ ≤ γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ f v) (hv : 1 ≤ f v) (hx : bracket v ≤ (f v)^α)
    (hP : 0 < P) (hJ : 1 ≤ J)
    (hg : ∀ r, 0 < r → Morrey.mass v r f ≤ P*bracket v^22*J*r^(2+ν₀)) :
    loss γ f v ≤ Morrey.price γ₀ * (f v)^(1-j*(γ₀+3)) +
      lossCost ν₀ σ P * J * (f v)^p := by
  have hp := hf.pos v
  have hX := bracket_pos v
  have hj := zero_lt_one.trans_le hJ
  have hh := frequency hγ H.law.soft he H.law.positive H.law.sum hf hc hm
    (show 0 < (f v)^(-j) by positivity) (by positivity : 0 ≤ P*bracket v^22*J) hg
  rw [Balance.inner hp,Balance.outer hp,show (2:ℝ)/2 = 1 by norm_num,Real.one_rpow] at hh
  have hc' := Morrey.shells_pos (2+ν₀) H.law.positive
  have ht := Scales.polynomial_bound hv hX hx H.outer.le
  have hy := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ Morrey.shells (2+ν₀) σ * P * J by positivity)
  have hz := one_le_mul_of_one_le_of_one_le hJ (Real.one_le_rpow hv H.p_pos.le)
  unfold lossCost
  linarith only [hh,hy,hz]

theorem moderate_toll (H : Scales γ₀ ν₀ σ k p q j α)
    (hM : 1 ≤ M) (hv : 0 < X) (hx : X ≤ M^α)
    (hP : 0 < P) (hR : 0 < R) (hJ : 1 ≤ J) :
    toll R P * X^22 * J * M^(σ*k) ≤ toll R P * J * M^p := by
  have ht := Scales.polynomial_bound hM hv hx H.middle.le
  have hj := zero_lt_one.trans_le hJ
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (toll_pos hR hP).le hj.le))


end FengWangKac.Boltzmann.Continuation.Partial
