import FengWangKac.BoltzmannPacketErrors

/-! # Concentration from the initial decomposition and two one-body test estimates -/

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

def Probe (μ ν : Measure Velocity) (b : Angular) (γ R t B : ℝ) (S U : Set Velocity) : Prop :=
  ∃ G : Pair → ℝ, Response G R γ b U ∧ RowBound G μ (B*R^2) ∧
    ν.real S ≤ errorCost B R t (meanPair G μ μ)

structure Expansion (μ ν : Measure Velocity) (b : Angular) (γ R t B : ℝ) : Prop where
  total : Probe μ ν b γ R t B (zone R) (separated (7*R/10))
  ball : ∀ z ∈ zone R,
    Probe μ ν b γ R t B (Metric.closedBall z (144/R)) (Metric.closedBall z (146/R))

def concentrationCost (ν D M : ℝ) :=
  max (2*stripCost ν D M + 1) (2*ballCost ν D M 146 + 1)

theorem expansion_concentration (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∀ᶠ R in atTop, ∀ t ∈ window R, ∀ μ ν : Measure Velocity, Split μ R M →
      Expansion μ ν b γ R t B →
      Concentration ν R (t * intensity γ R) (concentrationCost ν₀ D M) := by
  filter_upwards [negligible_remainder hγ hB hM,eventually_ge_atTop (1:ℝ)]
    with R hx hr t ht μ ν hS he
  have hp := (time_bounds ht).1
  have hR := zero_lt_one.trans_le hr
  have hi := intensity_pos γ hR
  have hq : 0 ≤ t*intensity γ R := by positivity
  have hK : 0 ≤ B * R^2 := by positivity
  constructor
  · obtain ⟨G,hG,hi,hν⟩ := he.total
    have hy := (hx t ht).trans (div_le_self hq (one_le_pow₀ hr))
    refine (hν.trans (absorb ht hy (hS.total hR hG hK hi hb hγ.nonpos))).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)
    exact le_of_eq (by ring)
  intro z hz
  obtain ⟨G,hG,hi,hν⟩ := he.ball z hz
  have hu := hS.ball hR hG hK hi hb hγ.nonpos hz (by norm_num : (0:ℝ) ≤ 146) (Subset.refl _)
  refine (hν.trans (absorb ht (hx t ht) hu)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hq) (by positivity))
  exact le_of_eq (by ring)

theorem lower_of_expansion (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hα : 0 < α) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hi : ∀ᶠ j in atTop, InputBounds f (scale j) α)
    (hs : ∀ᶠ j in atTop, Nonempty (Split (velocityLaw f) (scale j) M))
    (he : ∀ᶠ j in atTop, ∀ t ∈ window (scale j), ∀ n : ℕ, 2 ≤ n →
      IsProbabilityMeasure (π₁ n t) ∧ Expansion (velocityLaw f) (π₁ n t) b γ (scale j) t B) :
    Lower (fun _ hn => hf.datum.solution hn hb.folded hγ.nonpos) π₁ γ := by
  refine logarithmic_obstruction hf hγ hb hα hi (M := concentrationCost ν₀ K M) ?_
  filter_upwards [hs,he,scale_top.eventually (expansion_concentration hγ hb hB hM)]
    with j hj hx hy t ht n hn
  obtain ⟨hm,hx'⟩ := hx t ht n hn
  exact ⟨hm,hy t ht _ _ hj.some hx'⟩

end Packets

end FengWangKac.Boltzmann
