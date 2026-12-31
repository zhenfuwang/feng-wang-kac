import FengWangKac.BoltzmannHSEbpWindow

/-! # Geometry of radial and angular switches under a simultaneous translation -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
structure Switch (K A L r d d₀ : ℝ) : Prop extends Separation K A L r where
  active : L*r < d ∨ L*r < d₀
  shift : |d-d₀| ≤ r

def threshold (A r d : ℝ) := (A/2)*r/d

namespace Switch
variable (hs : Switch K A L r d d₀)
include hs

theorem lower : L*r-r < d := by
  have hh := (abs_le.mp hs.shift).1
  rcases hs.active with h|h <;> linarith [hs.positive]

theorem room : 32*r ≤ d := by
  linarith only [hs.lower,mul_le_mul_of_nonneg_right hs.distant hs.positive.le,hs.positive]

theorem margin : 8*A*r ≤ d-r := by
  have hh := mul_le_mul_of_nonneg_right hs.gap hs.positive.le
  linarith [hs.lower,mul_le_mul_of_nonneg_right hs.mid hs.positive.le,hs.positive]

theorem sep : r < d := by linarith [hs.room,hs.positive]

theorem pos : 0 < d := hs.positive.trans hs.sep

theorem left : d-r ≤ d₀ := by linarith [(abs_le.mp hs.shift).2]

theorem right : d₀ ≤ d+r := by linarith [(abs_le.mp hs.shift).1]

theorem pos' : 0 < d₀ := (sub_pos.mpr hs.sep).trans_le hs.left

theorem threshold_pos : 0 < threshold A r d :=
  div_pos (mul_pos (half_pos (zero_lt_one.trans_le hs.mid)) hs.positive) hs.pos

theorem threshold_low : threshold A r d ≤ A*r/(d+r) := by
  have hr := hs.positive
  have hd := hs.pos
  have hA := hs.mid
  rw [threshold,div_le_div_iff₀ hd (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hs.sep.le (show 0 ≤ A*r by positivity)]

theorem angle_high : A*r/(d-r) ≤ 1 :=
  (div_le_one (sub_pos.mpr hs.sep)).mpr (by
    linarith only [hs.margin,mul_nonneg (zero_le_one.trans hs.mid) hs.positive.le])

theorem ordered : A*r/(d+r) ≤ A*r/(d-r) :=
  div_le_div_of_nonneg_left
    (mul_nonneg (zero_le_one.trans hs.mid) hs.positive.le)
    (sub_pos.mpr hs.sep) (by linarith [hs.positive])

theorem width : A*r/(d-r) - A*r/(d+r) ≤ 8*(r/d)*threshold A r d := by
  have hr := hs.positive
  have hd := hs.pos
  have hA := zero_lt_one.trans_le hs.mid
  have hp := sub_pos.mpr hs.sep
  have hh := mul_le_mul_of_nonneg_left (show 2*r ≤ d by linarith [hs.room])
    hr.le
  have h₀ : 2*r^2 ≤ d^2 := by nlinarith [hs.sep]
  rw [threshold]
  field_simp
  nlinarith

theorem bridge {z : ℝ} (hz : d-r ≤ z) (hz' : z ≤ d+r) :
    A*r/z ∈ Icc (A*r/(d+r)) (A*r/(d-r)) := by
  have hp := sub_pos.mpr hs.sep
  have ha := mul_nonneg (zero_le_one.trans hs.mid) hs.positive.le
  exact ⟨div_le_div_of_nonneg_left ha (hp.trans_le hz) hz',
    div_le_div_of_nonneg_left ha hp hz⟩

theorem main : A*r/d ∈ Icc (A*r/(d+r)) (A*r/(d-r)) :=
  hs.bridge (by linarith [hs.positive]) (by linarith [hs.positive])

theorem other : A*r/d₀ ∈ Icc (A*r/(d+r)) (A*r/(d-r)) :=
  hs.bridge hs.left hs.right

end Switch

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
