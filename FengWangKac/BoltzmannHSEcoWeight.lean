import FengWangKac.BoltzmannCapMassLower

/-! # Localized quadratic probes with polynomial spatial decay -/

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
def square (r : ℝ) (z : Velocity) := r^2 + ‖z‖^2
def shade (n : ℕ) (r : ℝ) (y x : Velocity) := (r^2 / square r (x-y))^n
def focus (n : ℕ) (r : ℝ) (y : Velocity) (f : Velocity → ℝ) (x : Velocity) :=
  shade n r y x * sample (CapMass.cap r) f x
def LocalPeak (n : ℕ) (r : ℝ) (y : Velocity) (f : Velocity → ℝ) (x : Velocity) : Prop :=
  ∀ z, focus n r y f z ≤ focus n r y f x

theorem square_pos (hr : 0 < r) (z : Velocity) : 0 < square r z := by
  unfold square
  positivity

theorem shade_pos (hr : 0 < r) (n : ℕ) (x y : Velocity) :
    0 < shade n r y x :=
  pow_pos (div_pos (by positivity) (square_pos hr _)) n

theorem shade_le (hr : 0 < r) (n : ℕ) (x y : Velocity) :
    shade n r y x ≤ 1 :=
  pow_le_one₀ (shade_pos hr 1 x y |>.le |>.trans_eq (pow_one _))
    ((div_le_one (square_pos hr _)).mpr (le_add_of_nonneg_right (sq_nonneg _)))

theorem shade_self (hr : 0 < r) (n : ℕ) (x : Velocity) :
    shade n r x x = 1 := by
  simp [shade,square,div_self (show r^2 ≠ 0 by positivity)]

theorem LocalPeak.shift (hx : LocalPeak n r y f x) (hr : 0 < r) (z : Velocity) :
    sample (CapMass.cap r) f z ≤ (square r (z-y)/square r (x-y))^n * sample (CapMass.cap r) f x := by
  have hh := hx z
  refine (mul_le_mul_iff_right₀ (shade_pos hr n z y)).mp (hh.trans_eq ?_)
  rw [focus,← mul_assoc]
  congr 1
  rw [shade,shade,← mul_pow]
  congr 1
  have ha := square_pos hr (x-y)
  have hb := square_pos hr (z-y)
  field_simp

theorem square_ratio (hr : 0 < r) (hz : ‖z-x‖ ≤ K*r) (y : Velocity) :
    square r (z-y) / square r (x-y) ≤ 2+2*K^2 := by
  have he := norm_sub_le_norm_sub_add_norm_sub z x y
  refine (div_le_iff₀ (square_pos hr _)).mpr ?_
  have hh := pow_le_pow_left₀ (norm_nonneg (z-y)) (show ‖z-y‖ ≤ K*r+‖x-y‖ by linarith) 2
  unfold square
  nlinarith [sq_nonneg (K*r-‖x-y‖),sq_nonneg (K*‖x-y‖)]

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
