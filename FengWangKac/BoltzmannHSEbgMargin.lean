import FengWangKac.BoltzmannHSEbfDrift

/-! # The radius-dependent margin around a compact velocity ball -/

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

def rim (X δ r : ℝ) := X + r^δ

def margin (δ : ℝ) := min 1 ((2:ℝ)^δ-1)

def coefficient (M α δ : ℝ) := 2 * M * 2^α / (margin δ)^3

theorem rim_lower (hr : 0 < r) (X δ : ℝ) : X ≤ rim X δ r :=
  le_add_of_nonneg_right (by positivity)

theorem rim_high (hr : 0 < r) (hX : 1 ≤ X) (δ : ℝ) : 1 ≤ rim X δ r :=
  hX.trans (rim_lower hr _ _)

theorem rim_upper (hr : 0 < r) (hu : r ≤ 1) (hδ : 0 < δ) (X : ℝ) :
    rim X δ r ≤ X+1 :=
  add_le_add_left (Real.rpow_le_one hr.le hu hδ.le) X

theorem rim_mono (hr : 0 < r) (hs : r ≤ s) (hδ : 0 < δ) (X : ℝ) :
    rim X δ r ≤ rim X δ s :=
  add_le_add_left (Real.rpow_le_rpow hr.le hs hδ.le) X

theorem margin_pos (hδ : 0 < δ) : 0 < margin δ := by
  have h₂ : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  exact lt_min zero_lt_one (sub_pos.mpr h₂)

theorem margin_le (δ : ℝ) : margin δ ≤ 1 := min_le_left _ _

theorem coefficient_one (hM : 1 ≤ M) (hα : 0 < α) (hδ : 0 < δ) :
    1 ≤ coefficient M α δ := by
  have hp := margin_pos hδ
  have h₂ : 1 ≤ (2:ℝ)^α := (Real.one_lt_rpow (by norm_num) hα).le
  rw [coefficient,one_le_div (by positivity)]
  exact (pow_le_one₀ hp.le (margin_le δ)).trans (one_le_mul_of_one_le_of_one_le
    (by linarith) h₂)

theorem margin_gate (hr : 0 < r) (hs : r ≤ s) (hu : s ≤ 1) (hδ : 0 < δ)
    (hx : ‖x‖ ≤ rim X δ r) :
    (margin δ)^3 * s^(δ*3) ≤ gate (rim X δ (2*s)) x := by
  have hp := margin_pos hδ
  have hs' := hr.trans_le hs
  have he : s^(δ*3) = (s^δ)^3 := by
    rw [Real.rpow_mul hs'.le]
    norm_num
  rw [he,← mul_pow,gate]
  refine pow_le_pow_left₀ (by positivity) (le_max_of_le_right (le_min ?_ ?_)) _
  · exact mul_le_one₀ (margin_le δ) (by positivity) (Real.rpow_le_one hs'.le hu hδ.le)
  have hm : margin δ ≤ (2:ℝ)^δ-1 := min_le_right _ _
  rw [rim,Real.mul_rpow (by norm_num) hs'.le]
  unfold rim at hx
  linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ s^δ),
    Real.rpow_le_rpow hr.le hs hδ.le,hx]

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
