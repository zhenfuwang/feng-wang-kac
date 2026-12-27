import FengWangKac.BoltzmannFourthInduction

/-! # The large-change production theorem with a time-integrable truncated information -/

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
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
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
variable {hf : PositiveDensity f} {g₁ : Velocity → ℝ} {g₂ : Pair → ℝ}
variable {B₁ B₂ B₃ κ₀ : ℝ} {r₀ r₁ r₂ r₃ : ℝ}
variable {N m₀ k₀ j₀ l₀ : ℕ} {U₁ : Configuration 1 → ℝ}
variable {Q : Configuration m₀ → ℝ}
variable {g₁' : Velocity → ℝ} {g₂' : Pair → ℝ}

def fourthConstant (b : Angular) (γ c C a A : ℝ) :=
  fourthScale (largeFrequency b γ 1) c C a A

theorem fourthConstant_nonneg (b : Angular) (γ c C : ℝ) (ha : 0 < a) (hA : 0 < A) :
    0 ≤ fourthConstant b γ c C a A :=
  fourthScale_nonneg (largeFrequency_nonneg _ _ one_pos) ha hA _ _

theorem LogSlice.large_changes (hf : LogSlice f c C a A L)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R)
    (hn : 2 ≤ n) (he : ExchangeableDensity F) (hF : EntropyPair F (tensorDensity f))
    (hp : LogProduction (largeCut b γ ε) F f k) :
    let M := fourthConstant b γ c C a A
    production (largeCut b γ ε) F f k ≤
      6*M*normalizedEntropy F (tensorDensity f) + M*exp (-(a/4)*R^2) +
        (2*M + 256*gainInformation (largeCut b γ ε) f R)/n :=
  hp.fourth he hF hn hf.density hf.continuous.measurable hf.bounds (hf.fourth_kernel hγ hb hR ε)

/-- Both assertions of the fourth-root theorem, including every cutoff
and every energy sector on which the particle density is conditioned. -/
theorem fourth_root (hu : LogSolution b γ u T c C a A L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ θ l D) (hR : 1 ≤ R) (hε : GoodCut b ε) :
    let W := largeCut b γ ε
    let M := fourthConstant b γ c C a A
    (∀ t ∈ Icc 0 T, ∀ {n : ℕ}, 2 ≤ n → ∀ {K : ℝ} {x : State n},
      SectorLaw (lowEnergy K n) x → ∀ k : Fin n,
      production W x (u t) k ≤ 6*M*normalizedEntropy x (tensorDensity (u t)) +
        M*exp (-(a/4)*R^2) + (2*M+256*gainInformation W (u t) R)/n) ∧
    IntervalIntegrable (fun t => gainInformation W (u t) R) volume 0 T ∧
    (∫ t in (0:ℝ)..T, gainInformation W (u t) R) ≤
      informationCost b γ L c C a A T * R^8 := by
  intro W M
  refine ⟨?_,integrated_information hγ hb hu hR ε⟩
  intro t ht n hn K x hx k
  have hf := hu.slice t ht
  have hs := lowEnergy_sector K n
  have hp := (smallDeflection 1).compl.part (hε.part hγ)
  exact hf.large_changes hγ hb hR hn hx.symmetric (hx.entropy hs hf.density hf.bounds)
    (hp.finite_of_bounds hf.density hf.bounds hs hx k).log_production

end FengWangKac.Boltzmann
