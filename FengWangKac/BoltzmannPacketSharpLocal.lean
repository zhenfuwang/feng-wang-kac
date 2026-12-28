import FengWangKac.BoltzmannPacketConstructed

/-! # A single Schwartz density with a constructed flow, sharp cubic window and gain obstruction -/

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

/-- Choose the initial density once, before choosing either the speed exponent
or the angular kernel. No given classical solution or independent estimate
on its initial L¹ increment is needed. -/
theorem sharp_local_example :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, Example f c C L ∧
      ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l K : ℝ)
        (hb : PowerAngles b β ν (π/2) l K) (hγ : VerySoft γ) (T : ℝ), 0 < T →
      ∃ τ ∈ Ioc 0 T, ∃ u c' C' a M, ∃ h : LogSolution b γ u τ c' C' a (L+1) M,
        u 0 = f ∧ (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
        (∀ q : ℝ → Velocity → ℝ, q 0 = f → Appendix.Interior b γ q τ → EqOn q u (Icc 0 τ)) ∧
        VerySoftRates b γ u τ C' a (L+1) ∧
        OrdinaryObstruction (largeRate b γ) u ∧
        let X := fun n (hn : 2 ≤ n) => h.initial.datum.solution hn hb.folded hγ.nonpos
        (∀ n hn, WeakMaster b γ (u 0) C' a (fun t => X n hn t)) ∧
          PeakSequence X u γ ∧ CubicWindow X u := by
  obtain ⟨f,c,C,L,he⟩ := example_exists
  refine ⟨f,c,C,L,he,?_⟩
  intro b β ν γ l K hb hγ T hT
  obtain ⟨τ,hτ,u,c',C',a,M,hi,h,hm,hu,hr⟩ := very_soft_potentials he.initial_datum hb hγ hT
  obtain ⟨P,_,hp⟩ := h.logarithmic_rate hγ hb
  exact ⟨τ,hτ,u,c',C',a,M,h,hi,hm,hu,hr,he.regular_cost h hb hγ hτ.1 hi,
    fun _ hn => (hp hn).1,he.peak h hb hγ hτ.1 hi,he.regular_window h hb hγ hτ.1 hi⟩


end Packets

end FengWangKac.Boltzmann
