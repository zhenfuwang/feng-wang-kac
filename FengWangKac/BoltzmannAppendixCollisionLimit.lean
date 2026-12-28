import FengWangKac.BoltzmannAppendixSliceLimit

/-! # Simultaneous convergence of the density and the collision kernel -/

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

open Decay

structure RateLimit (b : Angular) (γ : ℝ) (rates : ℕ → Rate) : Prop where
  below : ∀ n z, rates n z ≤ full b γ z
  pointwise : ∀ z, Tendsto (fun n => rates n z) atTop (𝓝 (full b γ z))

theorem RateLimit.subseq (h : RateLimit b γ rates) (hp : StrictMono φ) :
    RateLimit b γ (rates ∘ φ) :=
  ⟨fun n => h.below (φ n),fun z => (h.pointwise z).comp hp.tendsto_atTop⟩

theorem RateLimit.paired (h : RateLimit b γ rates) (hb : b.Folded)
    (hs : ∀ n, Second (2*k₀) (seq n) L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (p : Pair) :
    Tendsto (fun n => Decay.paired (rates n) (seq n) (seq n) p) atTop
      (𝓝 (Decay.paired (full b γ) f f p)) := by
  unfold Decay.paired
  refine Tendsto.const_mul _ ?_
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hs n).flux_int (hs n) hb (h.below n) p).aestronglyMeasurable)
    ((b.second_integrable (incoming p)).const_mul
      (L*L*(tail k₀ p.1*tail k₀ p.2)*cost p*speed p^γ))
    (fun n => ae_of_all _ ((hs n).angular (hs n) hb (h.below n) p))
    (ae_of_all _ fun σ => ?_)
  have hp (q : Pair) : Tendsto (fun n => product (seq n) (seq n) q) atTop
      (𝓝 (product f f q)) := (ht _).mul (ht _)
  exact (h.pointwise (p,σ)).mul (((hp _).sub (hp p)).add ((hp _).sub (hp p)))

theorem RateLimit.collision (h : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : ∀ n, Second (2*k₀) (seq n) L) (hk : 4 ≤ k₀)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => Decay.collision (rates n) (seq n) (seq n) v) atTop
      (𝓝 (Decay.collision (full b γ) f f v)) := by
  unfold Decay.collision
  exact tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hs n).paired_int (hs n) hb hγ (h.below n) hk v).aestronglyMeasurable)
    ((radial_int hk hγ v).integrable.const_mul (L*L*tail k₀ v*(10*b.betaTwo)))
    (fun n => ae_of_all _ fun w => (hs n).paired_bound (hs n) hb hγ (h.below n) (v,w))
    (ae_of_all _ fun w => h.paired hb hs ht (v,w))

theorem RateLimit.soft (h : RateLimit b γ rates) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (v : Velocity) :
    Tendsto (fun n => Decay.collision (rates n) (seq n) (seq n) v) atTop (𝓝 (softQ b γ f v)) := by
  rw [← collision_self b γ (slice_limit hs ht).density]
  exact h.collision hb hγ (k₀ := 4) (fun n => slice_second (hs n) 8) le_rfl ht v

end Appendix

end FengWangKac.Boltzmann
