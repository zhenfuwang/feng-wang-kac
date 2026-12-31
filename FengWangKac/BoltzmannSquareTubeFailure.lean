import FengWangKac.BoltzmannSquareTubeIntegral
import FengWangKac.BoltzmannSquareTubeWindow
import FengWangKac.BoltzmannPacketConstructed

/-! # Obstruction to square integrability even at the smooth initial end -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

/-- For the fixed smooth datum used in the matching lower bound, no
integrable Hilbert-Schmidt envelope exists on any interval starting at
zero, for any positive representative of a viscosity limit. -/
theorem failure (hf : Datum f C a L) (hd : Data (velocityLaw f))
    (hP : P.Limit φ u) (hp : ∀ t ≥ 0, PositiveDensity (u t))
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1)
    (hT : 0 < T) (Z : ℝ → ℝ) : ¬ Envelope (full b γ) u T Z := by
  intro he
  obtain ⟨τ,hτ,q,c,K,r,B,h0,hq,_⟩ := hP.strong_initial hf hb hT
  have hh := log_start hq hb.folded P.soft hτ.1
  rw [h0] at hh
  obtain ⟨d,hd',hh'⟩ := window_lower hP hp hb hν hq h0 hh hd
  exact impossible hT he hd' hh'

theorem version_failure {g : SchwartzMap Velocity ℝ} (hf : Example g c C L)
    {S : Scheme b γ g} (hP : S.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    ¬ SquareCriterion b γ (version S φ) := by
  intro he
  obtain ⟨Z,hZ⟩ := he 1 one_pos
  exact failure hf.initial_datum hf.data (version_limit hP)
    (fun _ ht => version_density hP ht) hb hν one_pos Z hZ

theorem schwartz_obstruction :
    ∃ g : SchwartzMap Velocity ℝ, ∃ c C L, Example g c C L ∧
      ∀ {b : Angular} {β : ℝ → ℝ} {γ ν l D Λ : ℝ}, PowerAngles b β ν (π/2) l D →
      VerySoft γ → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ → γ + ν ≤ -2 →
      (∃ (S : Scheme b γ g) (φ : ℕ → ℕ) (u : ℝ → Velocity → ℝ), S.Limit φ u) ∧
      ∀ {S : Scheme b γ g} {φ : ℕ → ℕ} {u : ℝ → Velocity → ℝ},
        S.Limit φ u → ¬ SquareCriterion b γ (version S φ) := by
  obtain ⟨g,c,C,L,hg⟩ := example_exists
  refine ⟨g,c,C,L,hg,?_⟩
  intro b β γ ν l D Λ hb hγ hs hΛ hc
  obtain ⟨S⟩ := scheme_exists hg.initial_datum hb hγ hs hΛ hc
  exact ⟨⟨S,S.limit_exists⟩,fun hP => version_failure hg hP hb (by linarith [hγ.1])⟩

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
