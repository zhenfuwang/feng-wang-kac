import FengWangKac.BoltzmannPacketRingLaw

/-! # Recovering the complete law from the series of packet pairs -/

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

def ringLaw (B ε R : ℝ) := current (offset B ε R) R

def sequenceLaw (B ε : ℝ) := Measure.sum (fun j => ringLaw B ε (scale j))

theorem ring_finite (hB : 0 ≤ B) (hε : 0 < ε) (hR : 0 < R) :
    IsFiniteMeasure (ringLaw B ε R) := by
  haveI := offset_finite hB hε hR
  unfold ringLaw current
  infer_instance

theorem tail_law (hB : 1 ≤ B) (hε : 0 < ε) :
    velocityLaw (fun v => ε*tails B v) = sequenceLaw B ε := by
  let F (j : ℕ) (v : Velocity) := ENNReal.ofReal (ringProfile B ε (scale j) v)
  have he : (fun v => ENNReal.ofReal (ε*tails B v)) = ∑' j, F j := by
    funext v
    rw [ENNReal.tsum_apply]
    have ht := tail_series hB ε v
    exact ((ENNReal.ofReal_tsum_of_nonneg (fun j => ring_nonneg hε B (scale j) v)
      ht.summable).symm.trans (congrArg ENNReal.ofReal ht.tsum_eq)).symm
  rw [velocityLaw,he,withDensity_tsum (fun j => (ring_meas hB ε (scale_pos j)).ennreal_ofReal)]
  unfold sequenceLaw
  exact congrArg Measure.sum (funext fun j => ring_law hB hε (scale_pos j))

theorem law_split (hB : 1 ≤ B) (hε : 0 < ε) (hg : Measurable g) (hp : ∀ v, 0 ≤ g v)
    (hf : ∀ v, f v = g v + ε*tails B v) :
    velocityLaw f = velocityLaw g + sequenceLaw B ε := by
  have he : (fun v => ENNReal.ofReal (f v)) = (fun v => ENNReal.ofReal (g v)) +
      (fun v => ENNReal.ofReal (ε*tails B v)) := by
    funext v
    rw [Pi.add_apply,hf,ENNReal.ofReal_add (hp v) (mul_nonneg hε.le (tails_nonneg _ _))]
  rw [← tail_law hB hε,velocityLaw,he,withDensity_add_left hg.ennreal_ofReal]
  rfl

end Packets

end FengWangKac.Boltzmann
