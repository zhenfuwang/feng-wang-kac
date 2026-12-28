import FengWangKac.BoltzmannRelaxationConvergence
import FengWangKac.BoltzmannISVCorollary

/-! # Uniform entropic chaos from a Fisher bound or from the sphere criterion -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

/-- This version uses only a uniform bound on the square-root energy after time one. -/
theorem uniform (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hB : FisherBound u B) :
    let Z := particles hf hb.folded hγ
    GlobalRates b γ u C a Z ∧ Relaxes u (equilibriumDensity (u 0)) ∧
      UniformFloor u ∧ UniformChaos Z u := by
  have hr := relaxation hu hb hγ hB
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary (heat_pos hf) (bulk (u 0))
  have hl := Spread.uniform_floor hu hb hγ (hB.cubic hu) hg hr
  exact ⟨hu.global_rates hf hb hγ,hr,hl,(LongTime.transfer hu hf hb hγ hg hr hl).2⟩

/-- The angular hypothesis supplies the bound for a classical solution. -/
theorem classical (hu : GlobalClassical b γ u) (hf : Datum (u 0) C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    let Z := particles hf.slice hb.folded hγ
    GlobalRates b γ u C a Z ∧ Relaxes u (equilibriumDensity (u 0)) ∧
      UniformFloor u ∧ UniformChaos Z u := by
  have hr := hu.regular hf hb hγ
  exact uniform hr hf.slice hb hγ ((Fisher.monotone hu hf hb hγ hg hd).bound hr)

/-- The external analytic input here is the global existence and smoothing theorem. -/
theorem corollary (hex : ISV.Existence) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : ISV.Criterion (unfolded b) γ ν₀ Λ) :
    let Z := particles hf.slice hb.folded hγ
    ∃ u, ISV.Conclusions b γ f C a u Z ∧ Relaxes u (equilibriumDensity f) ∧
      UniformFloor u ∧ UniformChaos Z u := by
  obtain ⟨u,hi,hu⟩ := ISV.classical hex hf hb hγ hg
  subst f
  exact ⟨u,ISV.reference hu rfl hf hb hγ hg.gap hg.square,
    (classical hu hf hb hγ hg.gap hg.square).2⟩

end Relaxation

end FengWangKac.Boltzmann
