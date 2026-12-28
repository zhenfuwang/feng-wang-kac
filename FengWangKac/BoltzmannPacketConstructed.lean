import FengWangKac.BoltzmannVerySoftTheorem
import FengWangKac.BoltzmannPacketSchwartzCost

/-! # The normalized lower sequence for the regular solution from the packet datum -/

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

open Tilt

def PeakSequence (X : ∀ n, 2 ≤ n → ℝ → State n) (u : ℝ → Velocity → ℝ) (γ : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∃ times : ℕ → ℝ, (∀ n, 0 < times n) ∧ Tendsto times atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, times n ≤ (n:ℝ)^((-5:ℝ)/6) ∧
      times n ≤ (log n)^((6-γ)/2) * (n:ℝ)^((-7:ℝ)/8) ∧
      ∀ hn : 2 ≤ n, d * log n ^ 3 / (n:ℝ) ≤
        normalizedEntropy (X n hn (times n)) (tensorDensity (u (times n)))

theorem Example.initial_datum {g : SchwartzMap Velocity ℝ} (he : Example g c C L) :
    Appendix.Datum g C (1/512) L :=
  ⟨he.slice.density,g.smooth 2,he.slice.bounds.upper_pos,
    he.slice.bounds.decay,he.slice.logControl.nonneg,he.slice.bounds.upper,
    he.gradient,he.hessian⟩

theorem Example.peak (he : Example f α B M) (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T) (hu : u 0 = f) :
    PeakSequence (fun _ hn => h.initial.datum.solution hn hb.folded hγ.nonpos) u γ := by
  obtain ⟨P,_,hp⟩ := h.logarithmic_rate hγ hb
  have hd : Data (velocityLaw (u 0)) := hu.symm ▸ he.data
  apply ((log_start h hb.folded hγ ht).lower h.initial hd hb hγ).normalized
  filter_upwards [Ioc_mem_nhdsGT ht] with t ht'
  have hh := Ioc_subset_Icc_self ht'
  exact ⟨(h.slice t hh).density,fun _ hn => (hp hn).2.finite t hh⟩


end Packets

end FengWangKac.Boltzmann
