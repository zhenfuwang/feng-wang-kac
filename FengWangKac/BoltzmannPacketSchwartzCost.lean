import FengWangKac.BoltzmannPacketOrdinaryCost
import FengWangKac.BoltzmannPacketTaylorCost
import FengWangKac.BoltzmannPacketLogWindow

/-! # Finite ordinary gain integrals with eighth-power growth for the Schwartz example -/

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
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

open Decay Tilt

theorem classical_reference (h : ClassicalFlow b γ u T M) (hb : b.Folded)
    (hγ : VerySoft γ) (hf : LogSlice (u 0) c C a A L) :
    BoundedReference u T (amplitude c (loss b γ M A+1) T) A M := by
  refine ⟨h.reference hb hγ hf,?_,fun t ht v => (h.smooth t ht).value v |>.trans
    (mul_le_of_le_one_right h.initial.nonneg (tail_one _ _))⟩
  have hp : Continuous (fun z : ℝ × Velocity => (min T (max z.1 0),z.2)) := by fun_prop
  exact ((h.joint hb hγ).comp_continuous hp (fun z =>
    ⟨⟨le_min h.time.le (le_max_right _ _),min_le_left _ _⟩,mem_univ _⟩)).measurable

theorem log_reference (h : LogSolution b γ u T c C a A L) :
    BoundedReference u T c A C := by
  refine ⟨h.short_reference,h.curve.measurable,?_⟩
  intro t ht v
  have hs := h.slice t ht
  rw [Real.norm_of_nonneg (hs.density.pos v).le]
  refine (hs.bounds.upper v).trans (mul_le_of_le_one_right hs.bounds.upper_pos.le ?_)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hs.bounds.decay.le) (sq_nonneg _))

theorem Example.ordinary_cost (h : Example f c C L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ)
    (hu : ClassicalFlow b γ u T M) (hf : u 0 = f) :
    OrdinaryObstruction (largeRate b γ) u := by
  subst f
  exact (h.classical_cost hb hγ hu rfl).ordinary (largeRate_bounded hb hγ)
    (classical_reference hu hb.folded hγ h.slice) hu.time

theorem Example.regular_cost (he : Example f α B M) (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T) (hu : u 0 = f) :
    OrdinaryObstruction (largeRate b γ) u := by
  subst f
  exact (he.cost_obstruction hb hγ (log_start h hb.folded hγ ht)).ordinary
    (largeRate_bounded hb hγ) (log_reference h) ht

/-- A single choice of the initial density exhibits both the short-time cubic
entropy order and the time-integrated obstruction for the uncut large rate. -/
theorem schwartz_obstructions :
    ∃ f : SchwartzMap Velocity ℝ, ∃ c C L : ℝ, ∃ h : Example f c C L,
      ∀ (b : Angular) (β : ℝ → ℝ) (ν γ l K : ℝ)
        (hb : PowerAngles b β ν (π/2) l K) (hγ : VerySoft γ)
        (u : ℝ → Velocity → ℝ) (T M : ℝ),
      ClassicalFlow b γ u T M → u 0 = f →
      CubicWindow (fun _ hn => h.slice.datum.solution hn hb.folded hγ.nonpos) u ∧
      OrdinaryObstruction (largeRate b γ) u := by
  obtain ⟨f,c,C,L,h⟩ := example_exists
  exact ⟨f,c,C,L,h,fun _ _ _ _ _ _ hb hγ _ _ _ hu hi =>
    ⟨h.classical_window hb hγ hu hi,h.ordinary_cost hb hγ hu hi⟩⟩

end Packets

end FengWangKac.Boltzmann
