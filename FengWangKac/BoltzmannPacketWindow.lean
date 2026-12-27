import FengWangKac.BoltzmannTiltFirstRate
import FengWangKac.BoltzmannPacketTheorem

/-! # The maximum entropy on the shrinking time interval -/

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

/-- Both estimates use the same particle law, reference solution and time window. -/
def CubicWindow (X : ∀ n, 2 ≤ n → ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ d > 0, ∃ K > 0, ∀ᶠ n in atTop, ∀ hn : 2 ≤ n,
    let peak := sSup ((fun t => normalizedEntropy (X n hn t) (tensorDensity (u t))) ''
      Icc 0 ((n:ℝ)^((-5:ℝ)/6)))
    d * log n ^ 3 / (n:ℝ) ≤ peak ∧ peak ≤ K * log n ^ 3 / (n:ℝ)

theorem window_upper (hK : 0 ≤ K) (hn : 1 ≤ log (n:ℝ)) :
    K*(1+log (n:ℝ))^3/n ≤ (8*K)*log (n:ℝ)^3/n := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hp := zero_le_one.trans hn
  have hi := pow_le_pow_left₀ (add_nonneg zero_le_one hp)
    (show 1+log (n:ℝ) ≤ 2*log (n:ℝ) by linarith only [hn]) 3
  exact (mul_le_mul_of_nonneg_left hi hK).trans_eq (by ring)

theorem Lower.cubic_window (hl : Lower X (fun _ t => velocityLaw (u t)) γ)
    (hT : 0 < T) (hf : ∀ t ∈ Icc (0:ℝ) T, PositiveDensity (u t)) (hK : 0 < K)
    (hu : ∀ {n : ℕ} (hn : 2 ≤ n),
      FiniteRate (X n hn) u (min T ((n:ℝ)^((-5:ℝ)/6))) (K*(1+log (n:ℝ))^3/n)) :
    CubicWindow X u := by
  obtain ⟨d,hd,τ,hτ,_,he⟩ := hl
  refine ⟨d,hd,8*K,by positivity,?_⟩
  have hlog : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [he,eventually_duration hT,hlog.eventually (eventually_ge_atTop 1)]
    with n hn ht hg
  intro hn'
  have hi := hu hn'
  rw [min_eq_right ht] at hi
  have hmem : τ n ∈ Icc (0:ℝ) ((n:ℝ)^((-5:ℝ)/6)) := ⟨(hτ n).le,hn.1⟩
  have hh := to_density (hf (τ n) ⟨hmem.1,hn.1.trans ht⟩)
    (hi.finite _ hmem) (by omega : 0 < n) (hn.2.2 hn')
  refine ⟨hh.trans ?_,hi.uniform.trans (window_upper hK.le hg)⟩
  apply le_csSup
  · refine ⟨K*(1+log (n:ℝ))^3/n,?_⟩
    rintro _ ⟨t,he',rfl⟩
    exact hi.pointwise t he'
  exact ⟨τ n,hmem,rfl⟩

end Packets

end FengWangKac.Boltzmann
