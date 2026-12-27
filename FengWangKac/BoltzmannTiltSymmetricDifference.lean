import FengWangKac.BoltzmannTiltDifferenceRows
import FengWangKac.BoltzmannTiltCarre
import FengWangKac.BoltzmannMatchingKernel

/-! # A mixed difference for the sum over both label orders -/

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

theorem oriented_step (p : Pair) (σ : Direction) :
    p + tangent (shift p σ) = outgoing p σ := by
  rw [outgoing_shift]
  exact Prod.ext rfl (sub_eq_add_neg _ _).symm

theorem oriented_swap (p : Pair) (σ : Direction) :
    (outgoing p σ).swap + tangent (shift p σ) = p.swap := by
  rw [outgoing_shift]
  ext <;> simp [tangent,sub_eq_add_neg]

theorem swap_gap (p : Pair) (σ : Direction) :
    ‖(outgoing p σ).swap - p‖ ≤ 2*Boltzmann.speed p := by
  have hh : (outgoing p σ).swap-p = tangent (p.2-p.1-shift p σ) := by
    rw [outgoing_shift]
    apply Prod.ext <;> simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_swap,Prod.snd_swap,tangent] <;> abel
  rw [hh,tangent_norm]
  have he : ‖p.2-p.1‖ = Boltzmann.speed p := norm_sub_rev _ _
  refine (norm_sub_le _ _).trans ?_
  linarith only [he,shift_le_speed p σ]

theorem Differences.short (h : Differences Q M D) (p : Pair) (σ : Direction)
    (hs : ‖shift p σ‖ ≤ 1) (hr : Boltzmann.speed p ≤ 1) :
    Varies (2*D*Boltzmann.speed p*‖shift p σ‖)
      (Q p+Q p.swap) (Q (outgoing p σ)+Q (outgoing p σ).swap) := by
  let u := tangent (shift p σ)
  let v := (outgoing p σ).swap-p
  have hu : ‖u‖ = ‖shift p σ‖ := tangent_norm _
  have hv : ‖v‖ ≤ 2*Boltzmann.speed p := swap_gap _ _
  have hh := h.mixed p u v (by linarith only [hu,hs]) (by linarith only [hv,hr])
  rw [show p+v = (outgoing p σ).swap from add_sub_cancel _ _,oriented_swap,
    oriented_step,hu] at hh
  have hd := h.mixed_nonneg
  have hp := h.positive p
  have hr₀ := speed_nonneg p
  have hl : D*‖shift p σ‖*‖v‖ ≤ 2*D*Boltzmann.speed p*‖shift p σ‖ := by
    linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ D*‖shift p σ‖)]
  rw [Varies,abs_sub_comm,show Q p+Q p.swap-(Q (outgoing p σ)+Q (outgoing p σ).swap) =
    Q p.swap-Q (outgoing p σ).swap-(Q (outgoing p σ)-Q p) by ring]
  exact hh.trans (mul_le_mul hl (le_add_of_nonneg_right (h.positive _)) hp (by positivity))

theorem Differences.long (h : Differences Q M D) (p : Pair) (σ : Direction)
    (hs : ‖shift p σ‖ ≤ 1) :
    Varies (M*‖shift p σ‖) (Q p+Q p.swap) (Q (outgoing p σ)+Q (outgoing p σ).swap) := by
  have hh := tangent_norm (shift p σ)
  have ht : ‖tangent (shift p σ)‖ ≤ 2 := by linarith only [hh,hs]
  apply Varies.add
  · simpa only [oriented_step,hh,Varies] using h.first p _ ht
  have hi := h.first p.swap (-tangent (shift p σ)) (by rwa [norm_neg])
  have hv : p.swap + -tangent (shift p σ) = (outgoing p σ).swap := by
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add]
    exact (oriented_swap p σ).symm
  rwa [hv,norm_neg,hh] at hi

end Tilt

end Matching

end FengWangKac.Boltzmann
