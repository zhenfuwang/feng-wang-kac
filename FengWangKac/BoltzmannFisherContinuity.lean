import FengWangKac.BoltzmannFisherTime

/-! # Local Lipschitz continuity of the Fisher information in time -/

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

theorem increment (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T) :
    information (u t) - information (u s) ≤ cost b C a L (L^2+6*L) * ‖t-s‖ := by
  have hf := slice hu hq (Ioo_subset_Ioc_self ht)
  have hg := slice hu hq (Ioo_subset_Ioc_self hs)
  have hp := potential_test hf
  rw [← contact hf]
  refine (sub_le_sub_left (support hf hg) _).trans ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun _ hr => (test_derivative hu hq hb hγ hp hr).hasDerivWithinAt)
    (fun r hr => drift_bound (hq.slice r (Ioo_subset_Icc_self hr)) hb hγ hp)
    (convex_Ioo 0 T) hs ht

theorem continuous (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    ContinuousOn (fun r => information (u r)) (Ioo 0 T) := by
  suffices LipschitzOnWith (Real.nnabs (cost b C a L (L^2+6*L)))
      (fun r => information (u r)) (Ioo 0 T) from this.continuousOn
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [Real.coe_nnabs,Real.norm_eq_abs]
  refine (abs_sub_le_iff.mpr ⟨increment hu hq hb hγ hy hx,?_⟩).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
  rw [norm_sub_rev]
  exact increment hu hq hb hγ hx hy

end Fisher

end FengWangKac.Boltzmann
