import FengWangKac.BoltzmannTimeGain

/-! # Quantitative comparison of incoming directions and axial reflections -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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

theorem scaled_axis_gap (e d : Direction) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r * ‖(e : Velocity) - d‖ ≤ 2 * ‖r • (e : Velocity) - s • (d : Velocity)‖ := by
  let x := r • (e : Velocity)
  let y := s • (d : Velocity)
  have hx : ‖x‖ = r := by simp [x,norm_smul,abs_of_nonneg hr]
  have hy : ‖y‖ = s := by simp [y,norm_smul,abs_of_nonneg hs]
  have hh := abs_norm_sub_norm_le x y
  rw [hx,hy] at hh
  have he : r • ((e : Velocity)-d) = (x-y) + (s-r) • (d : Velocity) := by
    unfold x y
    module
  rw [← Real.norm_of_nonneg hr,← norm_smul,he,Real.norm_of_nonneg hr]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,unit_norm,mul_one,abs_sub_comm]
  change ‖x-y‖ + _ ≤ 2*‖x-y‖
  linarith only [hh]

theorem incoming_gap (p p' : Pair) :
    speed p * ‖(incoming p : Velocity) - incoming p'‖ ≤ 2*‖relative p - relative p'‖ := by
  have he := scaled_axis_gap (incoming p) (incoming p') (speed_nonneg p) (speed_nonneg p')
  rwa [relative_eq,relative_eq] at he

theorem axial_gap (e d σ : Direction) :
    ‖axial e σ - axial d σ‖ ≤ 4*‖(e : Velocity) - d‖ := by
  have hd : |dot e σ - dot d σ| ≤ ‖(e : Velocity)-d‖ := by
    have he := abs_real_inner_le_norm ((e : Velocity)-d) (σ : Velocity)
    rw [inner_sub_left,unit_norm,mul_one] at he
    exact he
  change ‖(mirror e σ : Velocity) - mirror d σ‖ ≤ _
  rw [mirror_vec,mirror_vec]
  have he : (2*dot e σ) • (e : Velocity) - σ - ((2*dot d σ) • (d : Velocity) - σ) =
      (2*dot e σ) • ((e : Velocity)-d) + (2*(dot e σ - dot d σ)) • (d : Velocity) := by module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num),unit_norm,mul_one]
  linarith only [hd,mul_le_mul_of_nonneg_right (abs_dot e σ) (norm_nonneg ((e : Velocity)-d))]

theorem bisector_gap (e d : Direction) :
    ‖(e : Velocity)-incoming ((e : Velocity),-(d : Velocity))‖ ≤ ‖(e : Velocity)-d‖ := by
  let p : Pair := (e,-(d : Velocity))
  have he := scaled_axis_gap e (incoming p) two_pos.le (speed_nonneg p)
  rw [relative_eq,show (2:ℝ) • (e : Velocity) - relative p = (e : Velocity)-d by
    simp only [relative,p]; module] at he
  exact le_of_mul_le_mul_left he two_pos

end FengWangKac.Boltzmann
