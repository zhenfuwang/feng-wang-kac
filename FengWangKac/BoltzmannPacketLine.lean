import FengWangKac.BoltzmannPacketLower

/-! # Axial coordinates and transverse separation of velocity packets -/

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

def axis (s : ℝ) : Velocity := s • (pole : Velocity)
def coord (v : Velocity) : ℝ := ⟪(pole : Velocity),v⟫_ℝ
def separated (r : ℝ) := {v : Velocity | ∀ s, r ≤ ‖v - axis s‖}
def segment (R : ℝ) : Set ℝ := Icc (19*R/20) R

theorem continuous_axis : Continuous axis := by unfold axis; fun_prop
theorem continuous_coord : Continuous coord := by unfold coord; fun_prop

theorem separated_meas (r : ℝ) : MeasurableSet (separated r) := by
  have he : separated r = ⋂ s, {v : Velocity | r ≤ ‖v - axis s‖} := by
    ext; simp [separated]
  rw [he]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (by fun_prop)).measurableSet

theorem coord_sub (v w : Velocity) : coord (v-w) = coord v - coord w := inner_sub_right _ _ _
theorem coord_add (v w : Velocity) : coord (v+w) = coord v + coord w := inner_add_right _ _ _
theorem coord_smul (s : ℝ) (v : Velocity) : coord (s • v) = s * coord v :=
  real_inner_smul_right _ _ _

@[simp] theorem axis_coord (s : ℝ) : coord (axis s) = s := by
  rw [axis,coord_smul,coord,real_inner_self_eq_norm_sq,unit_norm]
  ring

@[simp] theorem axis_norm (s : ℝ) : ‖axis s‖ = |s| := by
  rw [axis,norm_smul,unit_norm,mul_one,Real.norm_eq_abs]

theorem axis_sub (s t : ℝ) : axis s - axis t = axis (s-t) := (sub_smul _ _ _).symm
theorem axis_add (s t : ℝ) : axis s + axis t = axis (s+t) := (add_smul _ _ _).symm

theorem coord_le (v : Velocity) : |coord v| ≤ ‖v‖ := by
  simpa only [coord,unit_norm,one_mul] using abs_real_inner_le_norm (pole : Velocity) v

theorem coord_lip (v w : Velocity) : |coord v - coord w| ≤ ‖v-w‖ := by
  rw [← coord_sub]
  exact coord_le _

theorem close_triangle (x y z : Velocity) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem separated_close (hv : v ∈ separated r) (hd : ‖v-w‖ ≤ D)
    (hl : s+D ≤ r) : w ∈ separated s := by
  intro t
  linarith only [hv t,hd,hl,close_triangle v w (axis t)]

theorem axis_distance (v : Velocity) (s : ℝ) :
    ‖v-axis s‖^2 = ‖v‖^2 - 2*s*coord v + s^2 := by
  rw [norm_sub_sq_real,axis_norm,sq_abs,real_inner_comm,axis,real_inner_smul_left,coord]
  ring

theorem line_far (σ : Direction) (hσ : |dot pole σ| ≤ 1/2) (a d s : ℝ) :
    3/4*d^2 ≤ ‖axis a + d • (σ:Velocity) - axis s‖^2 := by
  rw [show axis a + d • (σ:Velocity) - axis s = d • (σ:Velocity) - axis (s-a) by
        rw [← axis_sub]; abel,
    axis_distance,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,sq_abs,coord_smul]
  change 3/4*d^2 ≤ d^2 - 2*(s-a)*(d*dot pole σ) + (s-a)^2
  have h := pow_le_pow_left₀ (abs_nonneg _) hσ 2
  rw [sq_abs] at h
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg d),sq_nonneg (s-a-d*dot pole σ)]

end Packets

end FengWangKac.Boltzmann
