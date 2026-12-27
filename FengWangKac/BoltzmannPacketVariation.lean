import FengWangKac.BoltzmannPacketFlux

/-! # From reflected angular increments to a one-step response bound -/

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
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}

theorem weakPair_hit (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < R)
    (hs : s ∈ locations R) (ht : t ∈ locations R)
    (hv : Near R s v) (hw : Near R t w) (hu : H₁ ⊆ separated (7*R/10))
    (hm : MeasurableSet H₁) (hψ : UnitTest ψ H₁) (hd : ContDiff ℝ 2 ψ)
    (ha : Curvature ψ A) :
    weakPair b ψ (v,w) ≤ (rays b (incoming (v,w))).real (hits (v,w) H₁) := by
  let p := (v,w)
  let F := hitRate b p H₁
  let e := incoming p
  have hi : Integrable F surface := hitRate_integrable hb p hm
  have hj : Integrable (fun σ => F (mirror e σ)) surface :=
    ((turn_preserving (axial e)).integrable_comp_emb (turn (axial e)).measurableEmbedding).mpr hi
  have he : (∫ σ, F (mirror e σ) ∂surface) = ∫ σ, F σ ∂surface :=
    (turn_preserving (axial e)).integral_comp' F
  have hh (σ : Direction) : weakAngle b ψ p σ ≤ 2*F σ + 2*F (mirror e σ) := by
    have h₁ := flux_hit hb.folded hr hs ht hv hw hu hψ σ
    have h₂ := flux_hit hb.folded hr hs ht hv hw hu hψ (mirror (incoming (v,w)) σ)
    rw [dot_mirror] at h₂
    change b (dot e σ) * (weakFlux ψ p σ + weakFlux ψ p (mirror e σ)) ≤ _
    rw [mul_add]
    exact add_le_add h₁ h₂
  have hu := integral_mono (ha.angle_integrable hd hb.folded p)
    ((hi.const_mul 2).add'' (hj.const_mul 2)) hh
  rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,
    integral_const_mul,he] at hu
  rw [weakPair,← hitRate_integral b (v,w) hm]
  change 1/4*(∫ σ, weakAngle b ψ p σ ∂surface) ≤ ∫ σ, F σ ∂surface
  linarith only [hu]

theorem variation_response (hb : PowerAngles b β ν₀ (π/2) l D) (hr : 0 < R)
    (hu : H₁ ⊆ separated (7*R/10)) (hm : MeasurableSet H₁) (hψ : UnitTest ψ H₁)
    (hd : ContDiff ℝ 2 ψ) (ha : Curvature ψ A) (γ : ℝ) :
    Response (above (variation b γ ψ)) R γ b H₁ := by
  refine ⟨above_meas (variation_meas b γ hd.continuous),fun _ => le_max_right _ _,
    fun p => by rw [above,above,variation_symmetric],hu,?_⟩
  intro s hs t ht v w hv hw
  have hp := Real.rpow_nonneg (speed_nonneg (v,w)) γ
  exact max_le (mul_le_mul_of_nonneg_left (weakPair_hit hb hr hs ht hv hw hu hm hψ hd ha) hp)
    (mul_nonneg hp measureReal_nonneg)

end Packets

end FengWangKac.Boltzmann
