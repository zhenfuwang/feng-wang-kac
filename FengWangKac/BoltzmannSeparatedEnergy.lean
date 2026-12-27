import FengWangKac.BoltzmannDeflectionMoment

/-! # Decay of angular variance for separated pairs in an energy band -/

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

theorem SmallChanges.angular_decay (h : SmallChanges W)
    (hb : PowerAngles b β ν₀ θ c C) (hw : ∀ z, W z ≤ full b γ z)
    (hγ : γ ≤ -2) (hδ : 0 ≤ δ) (hu : ν₀ < 2-2*δ)
    (hm : 1 ≤ m) (hp : m ≤ 64*speed p^2) :
    angularEnergy W p ≤ separatedCost b γ δ * m^(-δ) := by
  have hm' := zero_lt_one.trans_le hm
  rw [Real.rpow_neg hm'.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hm' _),mul_comm,
    angularEnergy,← integral_const_mul,separatedCost,← angleMoment_eq b _ (incoming p),
    ← integral_const_mul]
  exact integral_mono ((angularEnergy_integrable hb.folded hw p).const_mul _)
    ((hb.power_integrable hu (incoming p)).const_mul _)
    (h.scaled_bound hw hγ hδ hm hp)

def angularSaving (s : ℝ) := (2-s)/4

theorem angularSaving_pos (hs : s < 2) : 0 < angularSaving s := by
  unfold angularSaving
  linarith

theorem angularSaving_lt (hs : 0 < s) : angularSaving s < 1/2 := by
  unfold angularSaving
  linarith

theorem angularSaving_moment (hs : s < 2) : s < 2 - 2*angularSaving s := by
  unfold angularSaving
  linarith

theorem SoftPart.separated (h : SoftPart b γ W K)
    (hb : PowerAngles b β ν₀ θ c C) (hγ : VerySoft γ) (hs : SmallChanges W)
    (hm : 1 ≤ m) (hp : m ≤ 64*speed p^2) :
    angularEnergy W p ≤ separatedCost b γ (angularSaving ν₀) * m^(-angularSaving ν₀) :=
  hs.angular_decay hb h.dominated hγ.2 (angularSaving_pos hb.exponent.2).le
    (angularSaving_moment hb.exponent.2) hm hp

end FengWangKac.Boltzmann
