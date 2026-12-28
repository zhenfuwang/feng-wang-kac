import FengWangKac.LandauCutTranslate

/-! # Smoothness and parameter continuity of convolved kernel derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem convolve_smooth (hr : 0 < R) (hs : Supported f R) (hf : Continuous f)
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (convolve g f) := by
  rw [convolve_mean hr hs]
  exact (product_family hg (continuous_const.mul hf)).mean_smooth _

theorem convolve_word (hr : 0 < R) (hs : Supported f R) (hf : Continuous f)
    (hg : ContDiff ℝ ∞ g) (I : Word) :
    partialD I (convolve g f) = convolve (partialD I g) f := by
  rw [convolve_mean hr hs,convolve_mean hr hs,
    (product_family hg (continuous_const.mul hf)).word_mean]
  simp only [product_word hg I]

theorem convolve_joint {S : Set ℝ} (hs : ∀ t ∈ S, Supported (u t) R)
    (hc : ContinuousOn (Function.uncurry u) (S ×ˢ univ)) (hg : Continuous g) :
    ContinuousOn (fun z : ℝ × Velocity => convolve g (u z.1) z.2) (S ×ˢ univ) := by
  apply continuousOn_integral_of_compact_support
    (f := fun z : ℝ × Velocity => fun w => g (z.2-w)*u z.1 w) (isCompact_closedBall (0:Velocity) R)
  · exact (hg.comp (continuous_fst.snd.sub continuous_snd)).continuousOn.mul
      (hc.comp (continuous_fst.fst.prodMk continuous_snd).continuousOn
        (fun _ h => ⟨h.1.1,mem_univ _⟩))
  intro z w hz hw
  rw [hs z.1 hz.1 w (by simpa using hw),mul_zero]

theorem convolve_int (hs : Supported f R) (hf : Continuous f) (hg : Continuous g)
    (x : Velocity) : Integrable (fun w => g (x-w)*f w) := by
  refine ((hg.comp (continuous_const.sub continuous_id)).mul hf).integrable_of_hasCompactSupport ?_
  exact compact (R := R) fun w hw => by simp [hs w hw]

theorem convolve_split (hs : Supported f R) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) (x : Velocity) :
    convolve g f x = convolve g (fun w => h w*f w) x +
      convolve g (fun w => (1-h w)*f w) x := by
  have hm (k : Velocity → ℝ) : Supported (fun w => k w*f w) R := by
    intro w hw
    simp [hs w hw]
  rw [convolve,convolve,convolve,← integral_add (convolve_int (hm _) (hh.mul hf) hg x)
    (convolve_int (hm _) ((continuous_const.sub hh).mul hf) hg x)]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

end Cut

end Landau

end FengWangKac
