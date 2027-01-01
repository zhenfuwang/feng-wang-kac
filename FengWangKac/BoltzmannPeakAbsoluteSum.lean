import FengWangKac.BoltzmannPeakAbsoluteDisjoint

/-! # Summing endpoint changes over unordered disjoint intervals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical.Variation
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}
variable {E₁ : Set ℝ} {E₂ : ℕ → Set ℝ}
open scoped Interval NNReal
variable {I₀ : ℕ → ℝ × ℝ} {J₀ : Finset ℕ} {F₀ : ℝ → ℝ}
variable {X₀ : Set (ℝ × ℝ)} {x₀ y₀ : ℝ}

theorem sum_mono (h : MonotoneOn F (Icc s t)) (hs : s ≤ t)
    (hi : ∀ i ∈ J₀, (I₀ i).1 ∈ Icc s t ∧ (I₀ i).2 ∈ Icc s t)
    (hd : Set.PairwiseDisjoint (↑J₀) (fun i => uIoc (I₀ i).1 (I₀ i).2)) :
    ∑ i ∈ J₀, dist (F (I₀ i).1) (F (I₀ i).2) ≤ F t-F s := by
  let Q := fun i => uIoc (F (I₀ i).1) (F (I₀ i).2)
  have h₁ : Set.PairwiseDisjoint (↑J₀) Q :=
    fun i hi' j hj hn => image_disjoint h (hi i hi').1 (hi i hi').2
      (hi j hj).1 (hi j hj).2 (hd hi' hj hn)
  have h₂ : (⋃ i ∈ J₀, Q i) ⊆ Ioc (F s) (F t) := by
    refine iUnion₂_subset fun i hu => ?_
    obtain ⟨ha,hb⟩ := hi i hu
    exact Ioc_subset_Ioc
      (le_min (h (left_mem_Icc.mpr hs) ha ha.1) (h (left_mem_Icc.mpr hs) hb hb.1))
      (max_le (h ha (right_mem_Icc.mpr hs) ha.2) (h hb (right_mem_Icc.mpr hs) hb.2))
  have h₃ := measureReal_mono (μ := volume) h₂ measure_Ioc_lt_top.ne
  rw [measureReal_biUnion_finset h₁ (fun _ _ => measurableSet_Ioc)
    (fun _ _ => measure_Ioc_lt_top.ne),
    Real.volume_real_Ioc_of_le (h (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs)] at h₃
  simp_rw [Q,interval_measure] at h₃
  exact h₃

theorem sum_diff (h : MonotoneOn (F + F₀) (Icc s t)) (h₀ : MonotoneOn F₀ (Icc s t))
    (hs : s ≤ t)
    (hi : ∀ i ∈ J₀, (I₀ i).1 ∈ Icc s t ∧ (I₀ i).2 ∈ Icc s t)
    (hd : Set.PairwiseDisjoint (↑J₀) (fun i => uIoc (I₀ i).1 (I₀ i).2)) :
    ∑ i ∈ J₀, dist (F (I₀ i).1) (F (I₀ i).2) ≤ F t-F s + 2*(F₀ t-F₀ s) := by
  have h₁ := sum_mono h hs hi hd
  have h₂ := sum_mono h₀ hs hi hd
  have he (x y : ℝ) : dist (F x) (F y) ≤ dist ((F+F₀) x) ((F+F₀) y)+dist (F₀ x) (F₀ y) := by
    simpa only [Pi.add_apply,add_sub_cancel_right] using
      (dist_sub_sub_le (F x + F₀ x) (F₀ x) (F y + F₀ y) (F₀ y))
  refine (Finset.sum_le_sum (fun i (_ : i ∈ J₀) => he (I₀ i).1 (I₀ i).2)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h₁ h₂).trans_eq ?_
  simp only [Pi.add_apply]
  ring

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
