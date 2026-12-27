import FengWangKac.BoltzmannPacketProduct

/-! # Stability of relative speeds and both post-collisional velocities -/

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

def inputDistance (p q : Pair) := ‖p.1-q.1‖ + ‖p.2-q.2‖

theorem center_bound (p q : Pair) : ‖center p - center q‖ ≤ inputDistance p q / 2 := by
  rw [center,center,← smul_sub,norm_smul,Real.norm_of_nonneg (by norm_num)]
  unfold inputDistance
  linarith only [sum_distance p.1 p.2 q.1 q.2]

theorem relative_bound (p q : Pair) : ‖relative p - relative q‖ ≤ inputDistance p q := by
  simpa only [relative,inputDistance,← sub_eq_add_neg,neg_sub_neg,norm_sub_rev q.2 p.2] using
    sum_distance p.1 (-p.2) q.1 (-q.2)

theorem speed_bound (p q : Pair) : |speed p-speed q| ≤ inputDistance p q :=
  (abs_norm_sub_norm_le _ _).trans (relative_bound p q)

theorem collision_bound (p q : Pair) (σ : Direction) :
    ‖(outgoing p σ).1 - (outgoing q σ).1‖ ≤ inputDistance p q ∧
    ‖(outgoing p σ).2 - (outgoing q σ).2‖ ≤ inputDistance p q := by
  let y (p : Pair) := (2:ℝ)⁻¹ • (speed p • (σ : Velocity))
  have h : ‖y p - y q‖ ≤ inputDistance p q / 2 := by
    unfold y
    rw [← smul_sub,← sub_smul,norm_smul,norm_smul,unit_norm,Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹),Real.norm_eq_abs]
    linarith only [speed_bound p q]
  change ‖center p + y p - (center q + y q)‖ ≤ _ ∧ ‖center p - y p - (center q - y q)‖ ≤ _
  rw [show center p - y p - (center q - y q) = center p - center q - (y p - y q) by abel]
  have hu : ‖center p - center q‖ + ‖y p - y q‖ ≤ inputDistance p q :=
    by linarith only [center_bound p q,h]
  exact ⟨(sum_distance _ _ _ _).trans hu,(norm_sub_le _ _).trans hu⟩

theorem incoming_bound (p q : Pair) :
    speed p * ‖(incoming p : Velocity) - (incoming q : Velocity)‖ ≤ 2 * inputDistance p q := by
  rw [← Real.norm_of_nonneg (speed_nonneg p),← norm_smul,smul_sub,relative_eq]
  refine (close_triangle _ (relative q) _).trans ?_
  have h : ‖relative q - speed p • (incoming q : Velocity)‖ ≤ inputDistance p q := by
    rw [← relative_eq q,← sub_smul,norm_smul,Real.norm_eq_abs,unit_norm,mul_one,abs_sub_comm]
    exact speed_bound p q
  linarith only [relative_bound p q,h]

theorem incoming_axis (hs : s ∈ segment R) (hr : 0 < R) :
    incoming (axis s,axis (-R)) = pole := by
  have hp : 0 < s+R := by linarith only [hs.1,hr]
  apply Subtype.ext
  rw [incoming_eq (by rw [axis_speed hs hr.le]; exact hp.ne'),axis_speed hs hr.le]
  change (s+R)⁻¹ • (axis s-axis (-R)) = _
  rw [axis_sub,sub_neg_eq_add,axis,inv_smul_smul₀ hp.ne']

end Packets

end FengWangKac.Boltzmann
