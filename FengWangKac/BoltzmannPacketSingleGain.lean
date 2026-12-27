import FengWangKac.BoltzmannPacketTheorem

/-! # The matching observable for one bounded collision rate -/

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
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

theorem single_gain (P : Pattern R) (hf : LogSlice f c C a A L) (hn : 2 ≤ n)
    (hw : W.pair.Bounded K) (hγ : VerySoft γ) (hb : b.Folded)
    (hd : ∀ z, W z ≤ full b γ z) (hg : Creates W P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    P.gain f 0 C a L b d₀ K t ≤ (n:ℝ)⁻¹ * expectation (hf.datum.boundedFlow hn hw t) P.test := by
  have hu := hf.datum.bounded_evolution hn hw P.test_meas P.test_bound ht.1
  have hv := P.large_drift hf hn hw hγ hb hd hw hg ht hm
  have hp : 0 ≤ (n:ℝ)⁻¹ * expectation (tensorDensity f) (P.test (n := n)) :=
    mul_nonneg (by positivity) (integral_nonneg fun V =>
      mul_nonneg (tensorDensity_pos hf.density.pos V).le (P.test_nonneg V))
  rw [hu,mul_add]
  refine le_trans ?_ (le_add_of_nonneg_left hp)
  refine (sub_le_self _ ?_).trans hv
  have := ht.1
  unfold Matching.smallCost
  positivity

theorem single_trade (P : Pattern R) [IsProbabilityMeasure μ]
    (hf : LogSlice f c C a A L) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hγ : VerySoft γ) (hb : b.Folded) (hd : ∀ z, W z ≤ full b γ z)
    (hg : Creates W P.marked P.first P.second P.edge R d₀)
    (ht : t ∈ Icc 0 1) (hm : (∫ v in P.marked, f v) ≤ t) :
    ENNReal.ofReal ((n:ℝ)*P.gain f 0 C a L b d₀ K t - P.crowdCost μ n) ≤
      klDiv (ParticleFisher.law (hf.datum.boundedFlow hn hw t)) (law μ n) := by
  have hi := (hf.datum.bounded_law hn hw ht.1).entropy_pair hf.density hf.bounds
  exact P.trade hi (by omega) (single_gain P hf hn hw hγ hb hd hg ht hm)

end Packets

end FengWangKac.Boltzmann
