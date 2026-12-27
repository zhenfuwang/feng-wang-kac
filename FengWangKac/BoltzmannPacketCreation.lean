import FengWangKac.BoltzmannPacketBeltMass

/-! # A positive packet creation rate for full collisions and fixed large changes -/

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

def creation (b : Angular) (γ : ℝ) := (3:ℝ)^γ * beltMass b

theorem creation_pos (hb : PowerAngles b β ν₀ (π/2) l D) (γ : ℝ) :
    0 < creation b γ := mul_pos (by positivity) (belt_positive hb)

theorem packet_creates (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0) (hr : 100 ≤ R)
    (he : ∀ v ∈ first R, ∀ w ∈ second R, ∀ σ ∈ directions (incoming (v,w)) belt,
      W ((v,w),σ) = speed (v,w)^γ * b (dot (incoming (v,w)) σ)) :
    Creates W (separated (R/2)) (first R) (second R) (tube R 5) R (creation b γ * R^γ) := by
  have hR : 0 < R := by linarith
  refine ⟨fun _ hv _ hw => packet_unmarked hr hv hw,
    mul_nonneg (creation_pos hb γ).le (by positivity),?_⟩
  intro v hv w hw
  have hm := directions_meas (incoming (v,w)) belt_meas
  refine ⟨_,hm,?_,fun _ h => packet_hit hr hv hw h⟩
  rw [setIntegral_congr_fun hm (he v hv w hw),integral_const_mul,belt_integral]
  have hs := (packet_speed hr hv hw).1
  have hu := Real.rpow_le_rpow_of_nonpos (hR.trans_le hs.1) hs.2 hγ
  rw [Real.mul_rpow (by norm_num) hR.le] at hu
  rw [creation,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hu (belt_positive hb).le

theorem packet_cutoffs (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0) (hr : 100 ≤ R) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Creates (largeCut b γ ε) (separated (R/2)) (first R)
      (second R) (tube R 5) R (creation b γ * R^γ) := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε he hl
  exact packet_creates hb hγ hr fun _ hv _ hw _ h =>
    belt_cutoff hr hv hw h ⟨le_of_lt he,le_of_lt hl⟩ b γ

theorem packet_large (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : γ ≤ 0)
    (hr : 100 ≤ R) (ht : τ < R/2) :
    Creates (largePart (full b γ) τ) (separated (R/2)) (first R)
      (second R) (tube R 5) R (creation b γ * R^γ) := by
  refine packet_creates hb hγ hr ?_
  intro v hv w hw σ hσ
  have hd := ht.trans_le (belt_large hr hv hw hσ)
  have hp := (packet_speed hr hv hw).1.1
  rw [largePart,(smallDeflection τ).compl.inside _ (show ((v,w),σ) ∈
    (smallDeflection τ).compl.region from hd.not_ge),full_eq (by linarith only [hp,hr])]
  rfl

end Packets

end FengWangKac.Boltzmann
