import FengWangKac.BoltzmannPacketPerturbation

/-! # A uniformly non-grazing belt for collisions of opposite axial packets -/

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

def belt := Ioc (arccos (1/4)) (π/2)
def directions (e : Direction) (S : Set ℝ) := {σ : Direction | arccos (dot e σ) ∈ S}

theorem directions_meas (e : Direction) {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet (directions e S) := (measurable_arccos.comp (measurable_dot e)) hS

theorem belt_floor : 1/2 ≤ arccos (1/4) := by
  have h : π/3 ≤ arccos (1/4) := by
    have hx := Real.arccos_le_arccos (show 1/4 ≤ cos (π/3) by rw [cos_pi_div_three]; norm_num)
    rwa [arccos_cos (by positivity) (by linarith [Real.pi_pos])] at hx
  linarith [Real.two_le_pi]

theorem belt_cosine (h : σ ∈ directions e belt) : |dot e σ| ≤ 1/4 := by
  obtain ⟨hx,hy⟩ := h
  have he := abs_le.mp (abs_dot e σ)
  have hl := Real.arccos_le_pi_div_two.mp hy
  rw [abs_of_nonneg hl]
  by_contra! hu
  exact (not_le.mpr hx) (arccos_le_arccos hu.le)

theorem belt_angle (h : σ ∈ directions e belt) : 1/2 < arccos (dot e σ) :=
  belt_floor.trans_lt h.1

theorem small_inverse (hr : 100 ≤ R) : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)

theorem packet_speed (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R) :
    speed (v,w) ∈ Icc R (3*R) ∧ ‖(incoming (v,w) : Velocity) - (pole : Velocity)‖ ≤ 1/4 := by
  obtain ⟨s,hs,hd⟩ := hv
  have he : inputDistance (v,w) (axis s,axis (-R)) ≤ 2 := by
    exact (add_le_add hd.le (show ‖w-axis (-R)‖ < R⁻¹ from hw).le).trans (by
      linarith only [small_inverse hr])
  have hx := abs_le.mp ((speed_bound _ _).trans he)
  rw [axis_speed hs (by linarith)] at hx
  have h₁ : R ≤ speed (v,w) := by linarith only [hx.1,hs.1,hr]
  refine ⟨⟨h₁,by linarith only [hx.2,hs.2,hr]⟩,?_⟩
  have h₂ := incoming_bound (v,w) (axis s,axis (-R))
  rw [incoming_axis hs (by linarith)] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < speed (v,w) by linarith)
  linarith only [h₁,h₂,he,hr]

theorem packet_band (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R)
    (hσ : σ ∈ directions (incoming (v,w)) belt) : |dot pole σ| ≤ 1/2 := by
  have hx := abs_real_inner_le_norm ((incoming (v,w) : Velocity) - (pole:Velocity)) (σ:Velocity)
  rw [inner_sub_left,unit_norm,mul_one] at hx
  have hu : |dot (incoming (v,w)) σ - dot pole σ| ≤ 1/4 :=
    hx.trans (packet_speed hr hv hw).2
  rw [abs_le] at hu ⊢
  have hh := abs_le.mp (belt_cosine hσ)
  constructor <;> linarith

end Packets

end FengWangKac.Boltzmann
