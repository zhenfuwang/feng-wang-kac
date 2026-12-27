import FengWangKac.BoltzmannTiltRetained

/-! # Splitting a cutoff into the limited rate and small deflections -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

def limited (W U : Rate) : Rate where
  value z := min (W z) (U z)
  measurable := W.measurable.min U.measurable
  nonneg z := le_min (W.nonneg _) (U.nonneg _)
  reverse_eq z := by rw [W.reverse_eq,U.reverse_eq]
  exchange_eq z := by rw [W.exchange_eq,U.exchange_eq]

def remainderRate (W U : Rate) : Rate where
  value z := W z - limited W U z
  measurable := W.measurable.sub (limited W U).measurable
  nonneg _ := sub_nonneg.mpr (min_le_left _ _)
  reverse_eq z := by rw [W.reverse_eq,(limited W U).reverse_eq]
  exchange_eq z := by rw [W.exchange_eq,(limited W U).exchange_eq]

theorem split_rate (W U : Rate) :
    Combination W (limited W U) (remainderRate W U) 1 1 := by
  intro z
  change W z = 1 * limited W U z + 1 * (W z - limited W U z)
  ring

theorem remainder_axial (hw : Axial W) (hu : Axial W') :
    Axial (remainderRate W W') := by
  intro p σ
  change W _ - min (W _) (W' _) = W _ - min (W _) (W' _)
  rw [hw,hu]

theorem remainder_part (hw : SoftPart b₀ γ W K) (hu : Axial W') :
    SoftPart b₀ γ (remainderRate W W') K := by
  have hl (z : Event) : remainderRate W W' z ≤ W z :=
    sub_le_self _ ((limited W W').nonneg _)
  exact ⟨hw.folded,hw.lower,hw.upper,fun z => (hl z).trans (hw.dominated z),
    remainder_axial hw.axial hu,Rate.bounded_of_le hw.bounded hl⟩

theorem remainder_small (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b₀ γ z) :
    SmallChanges (remainderRate W (retained b₀ γ)) := by
  intro z hz
  by_contra! hd
  apply hz
  change W z - min (W z) (retained b₀ γ z) = 0
  rw [retained_large _ hγ hd.le,min_eq_left (hw z),sub_self]

def clipped (b : Angular) (γ ε : ℝ) : Rate :=
  limited (cutoff b γ ε) (retained b γ)

theorem clipped_le (b : Angular) (γ ε : ℝ) (z : Event) :
    clipped b γ ε z ≤ retained b γ z := min_le_right _ _

theorem clipped_eq (b : Angular) (γ ε : ℝ) (z : Event)
    (ha : cosine z.1 z.2 ≤ cos ε) (hr : ε ≤ Boltzmann.speed z.1) :
    clipped b γ ε z = retained b γ z := by
  change min (cutoff b γ ε z) (retained b γ z) = _
  rw [cutoff_eq,if_pos ⟨ha,Or.inr hr⟩,min_eq_right (retained_le _ _ _)]

def rateClock (b : Angular) := speedup (capFrequency b)

theorem retained_clock (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ) :
    Clock (retained b₀ γ) (rateClock b₀) := clock_of_bound (retained_bounded hb hγ)

theorem clipped_clock (hb : PowerAngles b₀ β ν₀ θ c C) (hγ : VerySoft γ) (ε : ℝ) :
    Clock (clipped b₀ γ ε) (rateClock b₀) :=
  clock_of_bound (Rate.bounded_of_le (retained_bounded hb hγ) (clipped_le _ _ _))

end Tilt

end Matching

end FengWangKac.Boltzmann
