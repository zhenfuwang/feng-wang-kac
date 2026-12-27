import FengWangKac.BoltzmannPacketFaces

/-! # Open matching tubes and isolated axial input neighborhoods -/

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

def first (R : ℝ) := {v : Velocity | ∃ s ∈ segment R, ‖v-axis s‖ < R⁻¹}
def second (R : ℝ) := {w : Velocity | ‖w-axis (-R)‖ < R⁻¹}

def tube (R a : ℝ) := {p : Pair | ∃ s ∈ segment R, ∃ σ : Direction, |dot pole σ| ≤ 1/2 ∧
  ‖p.1-face R s σ‖ < a/R ∧ ‖p.2-face R s (-σ)‖ < a/R}

theorem first_open (R : ℝ) : IsOpen (first R) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro v ⟨s,hs,hv⟩
  exact ⟨{w | ‖w-axis s‖ < R⁻¹},fun _ h => ⟨s,hs,h⟩,
    isOpen_lt (by fun_prop) continuous_const,hv⟩

theorem second_open (R : ℝ) : IsOpen (second R) := isOpen_lt (by fun_prop) continuous_const

theorem tube_open (R a : ℝ) : IsOpen (tube R a) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨s,hs,σ,hσ,hv,hw⟩
  exact ⟨{p : Pair | ‖p.1-face R s σ‖ < a/R} ∩ {p : Pair | ‖p.2-face R s (-σ)‖ < a/R},
    fun _ h => ⟨s,hs,σ,hσ,h⟩,(isOpen_lt (by fun_prop) continuous_const).inter
      (isOpen_lt (by fun_prop) continuous_const),hv,hw⟩

theorem tube_symmetric (R a : ℝ) : Matching.Symmetric (tube R a) := by
  rintro v w ⟨s,hs,σ,hσ,hv,hw⟩
  exact ⟨s,hs,-σ,neg_band hσ,hw,by simpa only [neg_neg] using hv⟩

theorem tube_remote (hr : 100 ≤ R) : Remote (separated (R/2)) (tube R 5) := by
  rintro v hv x w hx ⟨s,hs,σ,hσ,h₁,_⟩
  change ‖x-face R s σ‖ < 5/R at h₁
  have hf := (face_bounds hs (by linarith) hσ).2.2
  apply hv
  refine separated_close hf (D := 5/R + 2) ?_ ?_
  · exact (close_triangle _ x _).trans (add_le_add (by rw [norm_sub_rev]; exact h₁.le) hx)
  have h₀ : 5/R ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

theorem offset_le (hr : 0 < R) (h : ‖v‖ ≤ 1) : ‖R⁻¹ • v‖ ≤ R⁻¹ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_of_le_one_right (by positivity) h

theorem offset_tube (hr : 0 < R) (hv : ‖v‖ ≤ 1) (h : ‖w + R⁻¹ • v - ξ‖ < 5/R) :
    ‖w-ξ‖ < 6/R := by
  refine lt_of_le_of_lt (close_triangle w (w+R⁻¹ • v) ξ) ?_
  rw [norm_sub_rev,add_sub_cancel_left]
  exact (add_lt_add_of_le_of_lt (offset_le hr hv) h).trans_eq (by ring)

def pattern (hr : 100 ≤ R) : Pattern R where
  marked := separated (R/2)
  first := first R
  second := second R
  edge := tube R 5
  enlarged := tube R 6
  scale := by linarith
  markedMeas := separated_meas _
  firstMeas := (first_open _).measurableSet
  secondMeas := (second_open _).measurableSet
  edgeMeas := (tube_open _ _).measurableSet
  enlargedMeas := (tube_open _ _).measurableSet
  symmetric := tube_symmetric _ _
  remote := tube_remote hr
  enlarge := by
    rintro x y a b ha hb ⟨s,hs,σ,hσ,hx,hy⟩
    have hp : 0 < R := by linarith
    exact ⟨s,hs,σ,hσ,offset_tube hp ha hx,offset_tube hp hb hy⟩

end Packets

end FengWangKac.Boltzmann
