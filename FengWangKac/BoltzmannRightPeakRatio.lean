import FengWangKac.BoltzmannRightPeakHardy
import FengWangKac.BoltzmannRightPeakContradiction

/-! # Time and scale weights for the exponential averages -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

def massRatio (f g : Velocity → ℝ) (w : Velocity) (r : ℝ) :=
  Backward.average g w r / (unitSize f*r^2)

theorem ratio_bounds (hl : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r) (w : Velocity) :
    massRatio f (u t) w r ∈ Icc (0:ℝ) 1 := by
  have hh := unit_pos f
  exact ⟨div_nonneg (average_nonneg (hl.density t ht) _ _) (by positivity),
    (div_le_one (by positivity : 0 < unitSize f*r^2)).mpr (average_ceiling hl ht hr w)⟩

theorem ratio_id (f g : Velocity → ℝ) (w : Velocity) (hr : 0 < r) :
    Backward.average g w r = unitSize f * massRatio f g w r * r^2 := by
  have hh := unit_pos f
  unfold massRatio
  field_simp

def duration (A T t : ℝ) := (T-t)^(A⁻¹)

theorem duration_pos (ht : t < T) (A : ℝ) : 0 < duration A T t :=
  Real.rpow_pos_of_pos (sub_pos.mpr ht) _

theorem duration_mono (ha : 0 < A) (ht : t < T) (hs : s ≤ t) :
    duration A T t ≤ duration A T s :=
  Real.rpow_le_rpow (sub_nonneg.mpr ht.le) (sub_le_sub_left hs T) (by positivity)

theorem duration_pow (ha : 0 < A) (ht : t < T) : duration A T t ^ A = T-t :=
  Real.rpow_inv_rpow (sub_nonneg.mpr ht.le) ha.ne'

def ratio (P₂ : Powers γ ν₀ A) (ρ T t r X : ℝ) :=
  duration A T t * X / (max ρ r)^P₂.p

theorem ratio_bound (P₂ : Powers γ ν₀ A) (hρ : 0 < ρ) (ht : t ∈ Ico s T)
    (hx : X ∈ Icc (0:ℝ) 1) :
    ratio P₂ ρ T t r X ≤ duration A T s / ρ^P₂.p := by
  have hh := duration_pos (ht.1.trans_lt ht.2) A
  exact div_le_div₀ hh.le ((mul_le_of_le_one_right (duration_pos ht.2 A).le hx.2).trans
    (duration_mono P₂.pos ht.2 ht.1)) (by positivity)
    (Real.rpow_le_rpow hρ.le (le_max_left _ _) P₂.ppos.le)

def threshold (A s T K : ℝ) := max (duration A T s) ((2*K)^(A⁻¹))

theorem threshold_pos (hs : s < T) (A K : ℝ) : 0 < threshold A s T K :=
  lt_max_of_lt_left (duration_pos hs A)

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
