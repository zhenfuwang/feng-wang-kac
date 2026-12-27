import FengWangKac.BoltzmannPacketSelection

/-! # The admissible axial interval for a small target ball -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}

def longPoint (s : ℝ) (ξ : Velocity) := axis s + ξ
def shortPoint (R : ℝ) (η : Velocity) := axis (-R) + η

theorem long_near (s : ℝ) (h : ‖ξ‖ ≤ R/500) : Near R s (longPoint s ξ) := by
  simpa only [Near,longPoint,add_sub_cancel_left] using h

theorem short_near (h : ‖η‖ ≤ R/500) : Near R (-R) (shortPoint R η) := long_near _ h

def reachInterval (R A : ℝ) (z ξ η : Velocity) :=
  Metric.closedBall (recover R z) (10 * (A/R + (‖ξ‖ + ‖η‖)))

theorem output_location (hr : 0 < R) (hs : s ∈ segment R) (hz : z ∈ zone R)
    (h : (outgoing (longPoint s ξ,shortPoint R η) σ).1 ∈ Metric.closedBall z (A/R) ∨
         (outgoing (longPoint s ξ,shortPoint R η) σ).2 ∈ Metric.closedBall z (A/R)) :
    s ∈ reachInterval R A z ξ η := by
  have he := collision_bound (longPoint s ξ,shortPoint R η) (axis s,axis (-R)) σ
  rw [axis_outgoing hs hr.le σ] at he
  have hh : inputDistance (longPoint s ξ,shortPoint R η) (axis s,axis (-R)) = ‖ξ‖+‖η‖ := by
    simp only [inputDistance,longPoint,shortPoint,add_sub_cancel_left]
  rw [hh] at he
  rw [reachInterval,Metric.mem_closedBall,Real.dist_eq,abs_sub_comm]
  rcases h with h|h
  · rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at h
    exact (recover_bound hz hr hs σ).trans (mul_le_mul_of_nonneg_left
      ((close_triangle _ _ _).trans (add_le_add h he.1)) (by norm_num))
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at h
  exact (recover_bound hz hr hs (-σ)).trans (mul_le_mul_of_nonneg_left
    ((close_triangle _ _ _).trans (add_le_add h he.2)) (by norm_num))

theorem interval_length (hr : 0 < R) (ha : 0 ≤ A) (z ξ η : Velocity) :
    volume.real (reachInterval R A z ξ η) = 20 * (A/R + (‖ξ‖+‖η‖)) := by
  rw [Measure.real,reachInterval,Real.closedBall_eq_Icc,Real.volume_Icc,
    show recover R z + 10*(A/R+(‖ξ‖+‖η‖)) - (recover R z - 10*(A/R+(‖ξ‖+‖η‖))) =
      20*(A/R+(‖ξ‖+‖η‖)) by ring,ENNReal.toReal_ofReal (by positivity)]

end Packets

end FengWangKac.Boltzmann
