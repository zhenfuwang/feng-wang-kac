import FengWangKac.BoltzmannRadialCost

/-! # Continuity of the truncated radial cost on regular slices -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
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
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

theorem cost_limit (hf : PositiveDensity f) (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (γ : ℝ) (x : Event) :
    Tendsto (fun n => cost γ (seq n) x) atTop (𝓝 (cost γ f x)) := by
  have hd (v : Velocity) : Tendsto (fun n => logGradient (seq n) v) atTop
      (𝓝 (logGradient f v)) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.continuousAt.tendsto.comp
      (score_limit (fun n => (hs n).logControl) (log_limit hs ht) v)
  have hp (p : Pair) := (ht p.1).mul (ht p.2)
  have hg (p : Pair) : Tendsto (fun n => component (seq n) p) atTop (𝓝 (component f p)) :=
    tendsto_const_nhds.inner ((hd p.1).sub (hd p.2))
  have hh := (hp (before x)).add (hp (after x))
  have hr := ((hp (before x)).sub (hp (after x))).div hh
    (add_pos (product_pos hf _) (product_pos hf _)).ne'
  exact (Mismatch.residual_limit hf ht x).min ((hh.div_const 4).mul
    ((((hg (after x)).sub (hg (before x))).sub (hr.const_mul _)).pow 2))

theorem diss_limit (hf : PositiveDensity f) (hb : b.Folded) (hγ : VerySoft γ) (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => diss b γ (seq n)) atTop (𝓝 (diss b γ f)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (cost_meas (hs n).continuous.measurable γ).aestronglyMeasurable)
    (Mismatch.majorant_int hb (hs 0).bounds.decay hγ C L)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ (cost_limit hf hs ht γ))
  rw [Real.norm_of_nonneg (cost_nn (hs n).density γ x)]
  refine (min_le_left _ _).trans ?_
  simpa [Mismatch.majorant] using remainder_bound (hs n) 1 x.1 x.2

theorem diss_continuous (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    ContinuousOn (fun t => diss b γ (u t)) (Icc 0 T) := by
  intro t ht
  apply tendsto_of_seq_tendsto
  intro ts hs
  have he : ∀ᶠ n in atTop, ts n ∈ Icc 0 T := hs.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  apply diss_limit (hu.slice t ht).density hb hγ (fun n => hu.slice _ (hN (n+N) (Nat.le_add_left _ _)))
  intro v
  exact ((hu.continuous_time v t ht).tendsto.comp hs).comp (tendsto_add_atTop_nat N)

end Radial
end Fisher
end FengWangKac.Boltzmann
