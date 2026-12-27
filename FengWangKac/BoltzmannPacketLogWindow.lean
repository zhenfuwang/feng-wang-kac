import FengWangKac.BoltzmannPacketLogWeak
import FengWangKac.BoltzmannPacketCubic

/-! # Sharpness of the short-time exponent for regular packet solutions -/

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

theorem log_bounded (h : LogSlice f c C a A L) : BoundedDensityAt f C :=
  ⟨h.density.integrable,ae_of_all _ (fun v => (h.density.pos v).le),h.density.mass,
    ae_of_all _ h.bounds.upper_const⟩

theorem log_start (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ht : 0 < T) :
    DensityStart b γ u (u 0) T (fluxPrice b L C a * weightMass (a/8)) C := by
  have ha := h.initial.bounds.decay
  have hl := h.initial.logControl.nonneg
  refine ⟨ht,EventuallyEq.rfl,mul_nonneg (fluxPrice_nonneg b hl C ha) (weightMass_nonneg _),
    log_bounded h.initial,fun t hs => log_bounded (h.slice t hs),?_,
    fun _ hs _ hd hk => log_weak_test h hb hγ hs hd hk⟩
  intro t hs
  refine (integral_mono ((h.slice t hs).density.integrable.sub'
    h.initial.density.integrable).abs
    ((weight_int (by positivity : 0 < a/8)).const_mul _) (solution_gap hb hγ h hs)).trans_eq ?_
  rw [integral_const_mul,weightMass]
  ring

/-- The lower bound and the cubic upper bound use the same reference solution.
The propagated Gaussian constants may differ from those of the example. -/
theorem log_cubic_window (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ)
    (ht : 0 < T) (he : Data (velocityLaw (u 0))) :
    CubicWindow (fun _ hn => h.initial.datum.solution hn hb.folded hγ.nonpos) u := by
  obtain ⟨P,hP,hv⟩ := h.cubic_rate hγ hb
  have hl := (log_start h hb.folded hγ ht).lower h.initial he hb hγ
  exact hl.cubic_window ht (fun t hs => (h.slice t hs).density)
    hP (fun {_} hn => (hv hn).2)

theorem Example.regular_window (he : Example f α B M) (h : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l K) (hγ : VerySoft γ) (ht : 0 < T) (hu : u 0 = f) :
    CubicWindow (fun _ hn => h.initial.datum.solution hn hb.folded hγ.nonpos) u :=
  log_cubic_window h hb hγ ht (hu.symm ▸ he.data)

end Packets

end FengWangKac.Boltzmann
