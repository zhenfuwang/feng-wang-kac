import FengWangKac.BoltzmannTiltSmallDecay

/-! # Splitting the full non-cutoff operator at the retained rate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def smallRemainder (b : Angular) (γ : ℝ) := remainderRate (full b γ) (retained b γ)

theorem remainder_le (b : Angular) (γ : ℝ) (z : Event) :
    smallRemainder b γ z ≤ full b γ z :=
  sub_le_self _ ((limited _ _).nonneg _)

theorem retained_sum (b : Angular) (γ : ℝ) (z : Event) :
    retained b γ z + smallRemainder b γ z = full b γ z := by
  change retained b γ z + (full b γ z - min (full b γ z) (retained b γ z)) = _
  rw [min_eq_right (retained_le _ _ _),add_sub_cancel]

theorem density_sum (hf : LogSlice f c C a A L) (hb : b₀.Folded) (γ : ℝ) (p : Pair) :
    densityExcess (full b₀ γ) f p = densityExcess (retained b₀ γ) f p +
      densityExcess (smallRemainder b₀ γ) f p := by
  have hi := hf.density_integrable hb (retained_le b₀ γ) p
  have hj := hf.density_integrable hb (remainder_le b₀ γ) p
  simp only [densityExcess_eq]
  rw [← mul_add,← integral_add hi hj]
  congr 1
  apply integral_congr_ae
  filter_upwards with σ
  rw [← add_mul,retained_sum]

def relativePrice (b : Angular) (L C R : ℝ) := projectionCost b L C (2+R^2)

theorem relativePrice_nonneg (b : Angular) (hl : 0 ≤ L) (hc : 0 ≤ C) (R : ℝ) :
    0 ≤ relativePrice b L C R :=
  add_nonneg (mul_nonneg (lowCost_nonneg _ hl (by positivity)) (radialEnvelope_pos hc).le)
    zero_le_one

theorem retained_remainder (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (R : ℝ) (x : Velocity) :
    |softQ b₀ γ f x - Boltzmann.Q (retained b₀ γ) f f x| ≤
      relativePrice b₀ L C R * f x + fluxPrice b₀ L C a * farScale a R * weight (a/8) x := by
  have hi := hf.density_finite hb.folded (retained_le b₀ γ) hγ x
  have hj := hf.density_finite hb.folded (remainder_le b₀ γ) hγ x
  have hr : SmallChanges (smallRemainder b₀ γ) :=
    remainder_small hγ (fun _ => le_rfl)
  rw [softQ,← densityProjection_eq]
  simp_rw [density_sum hf hb.folded γ]
  rw [integral_add hi hj,densityProjection_eq,
    angularProjection_eq hf.density hf.continuous (retained_axial b₀ γ) (retained_bounded hb hγ),
    projection_product hf.density,add_sub_cancel_left]
  exact small_integral hf hb.folded hγ (remainder_le _ _) hr R x

end Tilt

end Matching

end FengWangKac.Boltzmann
