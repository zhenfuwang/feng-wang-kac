import FengWangKac.BoltzmannAppendixTilt

/-! # A simultaneous angular and initial approximation with a fixed Gaussian exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

/-- The allowed parameter ranges may depend on the time horizon, ceiling
and chosen Gaussian exponent. -/
def UniformWindows (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (hν : 0 < ν₀) (T B s c C a A L : ℝ) : Prop :=
  ∃ ε₀ > 0, ∃ δ₀ > 0, ∀ ε, ∀ he : ε ∈ Ioc 0 ε₀, ∀ δ ∈ Ioc 0 δ₀,
    ∃ (u : ℝ → Velocity → ℝ) (t : ℝ), t ≤ T ∧ u 0 = approximation f s δ ∧
      Window (full (tilted b (π/2) hν he.1) γ) u t c C a A L ∧
      (t < T → Reaches (u t) B)

theorem UniformWindows.scheme (hf : Datum f C' a' L') (hν : 0 < ν₀)
    (hs : s ∈ Ioc (0:ℝ) 1) (hw : UniformWindows b γ f hν T B s c C a A L) :
    Scheme b γ f T B c C a A L := by
  obtain ⟨ε₀,he,δ₀,hd,hh⟩ := hw
  choose flows stops ht hi hr hc using
    (fun n => hh _ (stepSize_range he n) _ (stepSize_range hd n))
  refine ⟨_,flows,stops,tilt_limit b (π/2) γ hν (fun n => (stepSize_range he n).1)
    (stepSize_limit ε₀),hr,ht,hc,fun v => ?_⟩
  simp_rw [hi]
  exact initial_limit hf (Ioc_subset_Icc_self hs) hd v

theorem UniformWindows.continuation (hf : Datum (u 0) C' a' L')
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T)
    (hs : s ∈ Ioc (0:ℝ) 1) (hw : UniformWindows b γ (u 0) hb.exponent.1 T B s c C a A L)
    (hu : Classical b γ u T) (hU : ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ U) (hB : U < B) :
    LogSolution b γ u T c C a A L :=
  (hw.scheme hf _ hs).continuation hb.folded hγ hT hu hU hB

theorem UniformWindows.local_conservative (hf : Datum f C' a' L')
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hT : 0 < T)
    (hs : s ∈ Ioc (0:ℝ) 1) (hw : UniformWindows b γ f hb.exponent.1 T B s c C a A L)
    (hB : C' < B) :
    ∃ τ ∈ Ioc 0 T, ∃ u, u 0 = f ∧ LogSolution b γ u τ c C a A L ∧
      (∀ t ∈ Icc 0 τ, SameMoments (u t) f) ∧
      (∀ q : ℝ → Velocity → ℝ, q 0 = f → Interior b γ q τ → EqOn q u (Icc 0 τ)) :=
  (hw.scheme hf _ hs).conservative hb.folded hγ hT
    (fun v => (hf.upper v).trans (bell_cap hf.amplitude.le hf.decay.le v)) hB

end Appendix

end FengWangKac.Boltzmann
