import FengWangKac.BoltzmannHSEcrBackward

/-! # Spatial decay of localized maxima at the terminal scale -/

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
open Interior
theorem weighted_shade (ha : a ∈ Ioc (0:ℝ) 1) (hn : k ≤ n) (x y : Velocity) :
    (1+‖y‖)^k * shade n a y x ≤ 2^k * (1+‖x‖)^k := by
  have h₁ := shade_pos ha.1 1 x y
  have h₂ := shade_le ha.1 1 x y
  have hd := (shade_decay ha.1 (le_refl 1) x y).trans ha.2
  have ht : ‖y‖ ≤ ‖x-y‖+‖x‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_sub_add _ _
  have hl : (1+‖y‖) * shade 1 a y x ≤ 2 * (1+‖x‖) := by
    nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_right ht h₁.le]
  have hp : shade n a y x ≤ shade 1 a y x ^ k := by
    rw [shade,shade,pow_one]
    rw [shade,pow_one] at h₁ h₂
    exact pow_le_pow_of_le_one h₁.le h₂ hn
  exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
    (by rw [← mul_pow,← mul_pow]; exact pow_le_pow_left₀ (by positivity) hl k)

def Light (f : Velocity → ℝ) (a κ ε : ℝ) (k : ℕ) : Prop :=
  ∀ x, (1+‖x‖)^k * sample (CapMass.cap a) f x ≤ ε*a^κ

theorem Light.transfer (hf : Density f) (hg : Density g) (ha : a ∈ Ioc (0:ℝ) 1)
    (hn : k ≤ n) (hn' : 1 ≤ n)
    (hh : Light g a κ (ε/(2*2^k)) k)
    (ht : ∀ y, shadow n a y f ≤ 2*shadow n a y g) :
    Light f a κ ε k := by
  intro y
  obtain ⟨x,hx⟩ := attained hg ha.1 hn' y
  have hp := (cap_bound hf ha.1 hn' y).trans (ht y)
  rw [hx.eq,focus] at hp
  have h₁ := mul_le_mul_of_nonneg_right (weighted_shade ha hn x y)
    (CapMass.cap_nonneg hg a x)
  have h₂ := mul_le_mul_of_nonneg_left (hh x) (show (0:ℝ) ≤ 2*2^k by positivity)
  rw [← mul_assoc _ (ε/_) _, mul_div_cancel₀ _ (by positivity : (2:ℝ)*2^k ≠ 0)] at h₂
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  linarith only [h₁,h₂]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
