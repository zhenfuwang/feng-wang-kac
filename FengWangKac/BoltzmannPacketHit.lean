import FengWangKac.BoltzmannPacketBelt

/-! # Robustness of each selected collision under the mollification and angular cutoff -/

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

theorem packet_unmarked (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R) :
    v ∉ separated (R/2) ∧ w ∉ separated (R/2) := by
  obtain ⟨s,_,hs⟩ := hv
  have h : R⁻¹ < R/2 := by linarith only [small_inverse hr,hr]
  exact ⟨fun hx => (hs.trans h).not_ge (hx s),
    fun hx => ((show ‖w-axis (-R)‖ < R⁻¹ from hw).trans h).not_ge (hx (-R))⟩

theorem offset_hit (hr : 0 < R) (ha : ‖ξ‖ ≤ 1) (h : ‖v-w‖ ≤ R⁻¹+R⁻¹) :
    ‖v+R⁻¹ • ξ - w‖ < 5/R := by
  refine lt_of_le_of_lt (close_triangle _ v _) ?_
  rw [add_sub_cancel_left]
  refine (add_le_add (offset_le hr ha) h).trans_lt ?_
  have : 0 < R⁻¹ := by positivity
  rw [div_eq_mul_inv]
  linarith

theorem packet_hit (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R)
    (hσ : σ ∈ directions (incoming (v,w)) belt) :
    Robust (tube R 5) R (outgoing (v,w) σ) := by
  have hp : 0 < R := by linarith
  have h₁ := packet_band hr hv hw hσ
  obtain ⟨s,hs,hd⟩ := hv
  have he : inputDistance (v,w) (axis s,axis (-R)) ≤ R⁻¹ + R⁻¹ :=
    add_le_add hd.le (show ‖w-axis (-R)‖ < R⁻¹ from hw).le
  have hu := collision_bound (v,w) (axis s,axis (-R)) σ
  rw [axis_outgoing hs hp.le] at hu
  intro x y hx hy
  exact ⟨s,hs,σ,h₁,offset_hit hp hx (hu.1.trans he),offset_hit hp hy (hu.2.trans he)⟩

theorem belt_large (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R)
    (hσ : σ ∈ directions (incoming (v,w)) belt) :
    R/2 ≤ deflection ((v,w),σ) := by
  have hx := (packet_speed hr hv hw).1.1
  unfold deflection
  exact (show R/2 = R * (1/2) by ring).le.trans
    (mul_le_mul hx (belt_angle hσ).le (by norm_num) (by linarith))

theorem belt_cutoff (hr : 100 ≤ R) (hv : v ∈ first R) (hw : w ∈ second R)
    (hσ : σ ∈ directions (incoming (v,w)) belt) (hε : ε ∈ Icc (0:ℝ) (1/2))
    (b : Angular) (γ : ℝ) :
    largeCut b γ ε ((v,w),σ) = speed (v,w)^γ * b (dot (incoming (v,w)) σ) := by
  have hx := (packet_speed hr hv hw).1.1
  have hs : speed (v,w) ≠ 0 := by linarith
  have hd : 1 < deflection ((v,w),σ) := by linarith only [hr,belt_large hr hv hw hσ]
  have hc : cosine (v,w) σ ≤ cos ε := by
    have ha := abs_le.mp (abs_cosine (v,w) σ)
    conv_lhs => rw [← cos_arccos ha.1 ha.2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hε.1 (arccos_le_pi _) (hε.2.trans (belt_angle hσ).le)
  rw [largeCut_eq,if_pos ⟨hd,hc,Or.inr (by linarith only [hr,hx,hε.2])⟩,full_eq hs]
  rfl

end Packets

end FengWangKac.Boltzmann
