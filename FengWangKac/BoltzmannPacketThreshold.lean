import FengWangKac.BoltzmannPacketSingleLower

/-! # A criterion for the lower bound with a fixed deflection threshold -/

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

theorem threshold_bounded (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ)
    (hτ : 0 < τ) :
    (largePart (full b γ) τ).pair.Bounded (largeFrequency b γ τ) :=
  (largePart_support _ _).bounded hτ hb hγ.2 (largePart_le _ _)

theorem threshold_lower (hf : LogSlice f c C a A L) (hd : Data (velocityLaw f))
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (hτ : 0 < τ) (hB : 0 ≤ B)
    (he : ∀ᶠ j in atTop, ∀ t ∈ window (scale j),
      IsProbabilityMeasure (curve t) ∧ Expansion (velocityLaw f) (curve t) b γ (scale j) t B) :
    Lower (fun _ hn => hf.datum.boundedFlow hn (threshold_bounded hb hγ hτ))
      (fun _ => curve) γ := by
  obtain ⟨α,M,hα,hM,hi⟩ := hd
  refine retained_lower hf hγ hb (threshold_bounded hb hγ hτ) (largePart_le _ _) hα
    (hi.mono fun _ hx => hx.input hf.density) ?_ (M := concentrationCost ν₀ K M) ?_
  · filter_upwards [eventually_ge_atTop (100:ℝ),eventually_gt_atTop (2*τ)] with R hr ht
    exact packet_large hb hγ.nonpos hr (by linarith)
  filter_upwards [hi,he,scale_top.eventually (expansion_concentration hγ hb hB hM)]
    with j hj hx hy t ht
  obtain ⟨hm,hx'⟩ := hx t ht
  exact ⟨hm,hy t ht _ _ hj.split.some hx'⟩

end Packets

end FengWangKac.Boltzmann
