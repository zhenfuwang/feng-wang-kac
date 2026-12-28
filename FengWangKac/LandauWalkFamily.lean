import FengWangKac.LandauWalkStability
import FengWangKac.SharpCommonTaylor

/-! # Joint continuity of every spatial derivative of a jump family -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}

/-- Only continuity in the integration variable is required, including
when the amplitude is the square root of a nonnegative density. -/
structure Family (g : Velocity → Velocity → ℝ) : Prop where
  regular : ∀ w, ContDiff ℝ ∞ (g w)
  joint : ∀ I : Word, Continuous (fun z : Velocity × Velocity => partialD I (g z.1) z.2)

theorem Family.tail (h : Family g₀) (I : Word) : Family (fun w => partialD I (g₀ w)) where
  regular w := smooth (h.regular w) I
  joint J := by
    simpa only [Ordered.derivative_append] using h.joint (J ++ I)

theorem Family.derivative (h : Family g₀) :
    Continuous (fun z : Velocity × Velocity => fderiv ℝ (g₀ z.1) z.2) := by
  have he : (fun z : Velocity × Velocity => fderiv ℝ (g₀ z.1) z.2) =
      fun z => ∑ i, partialD [i] (g₀ z.1) z.2 • EuclideanSpace.proj (𝕜 := ℝ) i := by
    funext z
    ext w
    rw [Sharp.Common.expansion,ContinuousLinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact continuous_finset_sum _ fun i _ => (h.joint [i]).smul continuous_const

theorem Family.add (h : Family g₀) (h' : Family g₁) : Family (fun w x => g₀ w x + g₁ w x) where
  regular w := (h.regular w).add (h'.regular w)
  joint I := by
    have he (w) := add_word (h.regular w) (h'.regular w) I
    simp_rw [he]
    exact (h.joint I).add (h'.joint I)

theorem Family.scale (h : Family g₀) (c : ℝ) : Family (fun w x => c * g₀ w x) where
  regular w := contDiff_const.mul (h.regular w)
  joint I := by
    have he (w) := scale_word (h.regular w) c I
    simp_rw [he]
    exact continuous_const.mul (h.joint I)

theorem family_shift (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (hg : Continuous g) :
    Family (fun w => f ∘ shift W (g w) w) where
  regular w := hf.comp (shift_smooth hW _ _)
  joint I := by
    let n := I.length
    obtain ⟨A,hA,he⟩ := pullback hW n
    let p (z : Velocity × Velocity) := (g z.1,z)
    have hp : Continuous p := (hg.comp continuous_fst).prodMk continuous_id
    have hj := (bundle_smooth hf n).continuous.comp ((jump_smooth hW).continuous.comp hp)
    have hB : Continuous (fun z : Velocity × Velocity =>
        bundle n (f ∘ shift W (g z.1) z.1) z.2) := by
      simp_rw [he f hf]
      exact hj.add ((hg.comp continuous_fst).smul ((hA.continuous.comp hp).clm_apply hj))
    exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨I,le_rfl⟩ : Index n)).continuous.comp hB

theorem family_centered (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (hg : Continuous g) :
    Family (fun w => centered W f (g w) w) :=
  ((family_shift hW hf hg).add (family_shift hW hf hg.neg)).scale _

end Walk

end Landau

end FengWangKac
