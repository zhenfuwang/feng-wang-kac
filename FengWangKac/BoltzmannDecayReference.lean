import FengWangKac.BoltzmannDecayGaussian

/-! # The one-particle reference conditions for a local classical solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Spin} {R₀ D₀ M₀ L₀ K₀ A₀ C₀ : ℝ} {ρ : Measure ℝ}

open Matching.Tilt

theorem ClassicalFlow.reference (h : ClassicalFlow b γ u T L)
    (hb : b.Folded) (hγ : VerySoft γ) (hf : LogSlice (u 0) c C a A M) :
    ShortReference u T (amplitude c (loss b γ L A+1) T) A := by
  have hi := hf.bounds
  have hc := amplitude_pos hi.lower_pos (loss b γ L A+1) T
  have he (t) (ht : t ∈ Icc (0:ℝ) T) :=
    h.lower hb hγ hf.density hi.lower_pos hi.exponent hi.lower ht
  refine ⟨h.time.le,hc,hi.exponent,?_,fun _ ht => ae_of_all _ (he _ ht)⟩
  intro t ht
  exact ⟨fun v => (mul_pos hc (exp_pos _)).trans_le (he _ ht v),
    (h.mass hb hγ ht).trans hf.density.mass⟩

/-- The initial logarithmic estimates need not be propagated. -/
theorem ClassicalFlow.cubic_rate (h : ClassicalFlow b γ u T L)
    (hb : PowerAngles b β ν θ l K) (hγ : VerySoft γ)
    (hf : LogSlice (u 0) c C a A M) :
    ∃ D > 0, ∀ {n : ℕ} (hn : 2 ≤ n),
      let X := hf.datum.solution hn hb.folded hγ.nonpos
      WeakMaster b γ (u 0) C a (fun t => X t) ∧
      FiniteRate X u (min T ((n:ℝ)^((-5:ℝ)/6))) (D*(1+log (n:ℝ))^3/n) :=
  (h.quadratic hb.folded hγ hf.density).cubic_rate hb hγ hf (h.reference hb.folded hγ hf)

end Decay

end FengWangKac.Boltzmann
