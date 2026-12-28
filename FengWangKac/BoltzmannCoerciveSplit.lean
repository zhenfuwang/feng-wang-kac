import FengWangKac.BoltzmannHardContrastScale

/-! # Separating the incoming, outgoing and dissipative logarithmic differences -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}

theorem dist_add (hx : 0 < x) (hy : 0 < y) (hu : 0 < u₀) (hv : 0 < v₀) :
    distance (x*u₀) (y*v₀) ≤ distance x y + distance u₀ v₀ := by
  rw [distance,log_mul hx.ne' hu.ne',log_mul hy.ne' hv.ne',add_sub_add_comm]
  exact abs_add_le _ _

theorem dist_triangle (x y z : ℝ) : distance x y ≤ distance x z + distance z y := by
  simpa [distance] using abs_sub_le (log x) (log z) (log y)

theorem distance_bound (hx : 0 < x) (hy : 0 < y) (hu : 0 < u₀) (hu' : 0 < u₁)
    (hv : 0 < v₀) (hv' : 0 < v₁) (hw : 0 < w₀) (hw' : 0 < w₁)
    (he : y*u₁ = v₁*w₁) :
    distance x y ≤ distance (x*u₀) (v₀*w₀) + distance u₀ u₁ +
      distance v₀ v₁ + distance w₀ w₁ := by
  have h₁ : distance x y ≤ distance (x*u₀) (y*u₁) + distance u₀ u₁ := by
    unfold distance
    rw [log_mul hx.ne' hu.ne',log_mul hy.ne' hu'.ne',add_sub_add_comm]
    simpa using abs_sub (log x - log y + (log u₀ - log u₁)) (log u₀ - log u₁)
  rw [he] at h₁
  linarith only [h₁,dist_triangle (x*u₀) (v₁*w₁) (v₀*w₀),dist_add hv hv' hw hw']

theorem dist_split (hx : 0 < x) (hy : 0 < y) (hu : 0 < u₀) (hu' : 0 < u₁)
    (hv : 0 < v₀) (hv' : 0 < v₁) (hw : 0 < w₀) (hw' : 0 < w₁)
    (he : y*u₁ = v₁*w₁) (hδ : 4*δ ≤ 1) :
    δ*distance x y ≤ distance (x*u₀) (v₀*w₀) ∨
    δ*distance x y ≤ distance u₀ u₁ ∨ δ*distance x y ≤ distance v₀ v₁ ∨
    δ*distance x y ≤ distance w₀ w₁ := by
  have h := distance_bound hx hy hu hu' hv hv' hw hw' he
  by_contra! hh
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hh
  linarith only [h,h₀,h₁,h₂,h₃,mul_le_mul_of_nonneg_right hδ (distance_nonneg x y)]

end HardRelaxation

end FengWangKac.Boltzmann
