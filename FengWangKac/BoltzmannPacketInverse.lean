import FengWangKac.BoltzmannPacketPattern

/-! # Recovering the axial location from either scattered velocity -/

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

def zone (R : ℝ) := {v : Velocity |
  ‖v‖ ≤ 2*R ∧ |coord v| ≤ 3*R/5 ∧ v ∈ separated (3*R/4)}

def recover (R : ℝ) (v : Velocity) := (‖v‖^2 + R*coord v) / (R+coord v)
def partner (R : ℝ) (v : Velocity) := axis (recover R v - R) - v

theorem zone_meas (R : ℝ) : MeasurableSet (zone R) :=
  (measurableSet_le continuous_norm.measurable measurable_const).inter
    ((measurableSet_le continuous_coord.abs.measurable measurable_const).inter (separated_meas _))

theorem recover_meas (R : ℝ) : Measurable (recover R) :=
  ((continuous_norm.measurable.pow_const _).add (measurable_const.mul continuous_coord.measurable)).div
    (measurable_const.add continuous_coord.measurable)

theorem partner_meas (R : ℝ) : Measurable (partner R) :=
  (continuous_axis.measurable.comp ((recover_meas R).sub measurable_const)).sub measurable_id

theorem face_norm (hs : s ∈ segment R) (hr : 0 ≤ R) (σ : Direction) : ‖face R s σ‖ ≤ R := by
  have hl : 0 ≤ (s+R)/2 := by linarith only [hs.1,hr]
  have hu : (s-R)/2 ≤ 0 := by linarith only [hs.2]
  unfold face
  refine (norm_add_le _ _).trans ?_
  rw [axis_norm,abs_of_nonpos hu,norm_smul,Real.norm_eq_abs,abs_of_nonneg hl,unit_norm]
  linarith

theorem recover_bound (hv : v ∈ zone R) (hr : 0 < R) (hs : s ∈ segment R) (σ : Direction) :
    |recover R v - s| ≤ 10 * ‖v-face R s σ‖ := by
  let x := face R s σ
  have hn : ‖x‖ ≤ R := face_norm hs hr.le σ
  have hd : 2*R/5 ≤ R + coord v := by linarith only [(abs_le.mp hv.2.1).1]
  have hp : 0 < R+coord v := by linarith
  have ha : |‖v‖^2-‖x‖^2| ≤ ‖v-x‖ * (3*R) := by
    rw [sq_sub_sq,mul_comm (‖v‖+‖x‖),abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith only [hv.1,hn])
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hb : |(R-s)*(coord v - coord x)| ≤ R * ‖v-x‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_mul (by linarith only [hs.1,hr]) (coord_lip v x) (abs_nonneg _) hr.le
  have he : ‖v‖^2 + R*coord v - s*(R+coord v) =
      (‖v‖^2-‖x‖^2) + (R-s)*(coord v - coord x) := by
    unfold x
    linarith only [face_orthogonal R s σ]
  rw [recover,div_sub' hp.ne',mul_comm (R+coord v) s,he,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  change ‖v-x‖*(3*R) + R*‖v-x‖ ≤ 10*‖v-x‖*(R+coord v)
  linarith only [mul_le_mul_of_nonneg_left hd (norm_nonneg (v-x))]

end Packets

end FengWangKac.Boltzmann
