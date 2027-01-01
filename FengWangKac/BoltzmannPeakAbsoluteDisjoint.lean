import FengWangKac.BoltzmannPhysicalPeakComparison

/-! # Disjoint intervals remain disjoint under monotone maps -/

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

theorem interval_measure (x y : ℝ) :
    volume.real (uIoc x y) = dist x y := by
  rw [Real.dist_eq]
  rcases le_total x y with h|h
  · rw [uIoc_of_le h,Real.volume_real_Ioc_of_le h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [uIoc_comm,uIoc_of_le h,Real.volume_real_Ioc_of_le h,abs_of_nonneg (sub_nonneg.mpr h)]

private theorem min_mem (hx : x ∈ E₀) (hy : y ∈ E₀) : min x y ∈ E₀ :=
  (min_choice x y).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

private theorem max_mem (hx : x ∈ E₀) (hy : y ∈ E₀) : max x y ∈ E₀ :=
  (max_choice x y).elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)

theorem image_disjoint (h : MonotoneOn F E₀) (hx : x ∈ E₀) (hy : y ∈ E₀)
    (hx' : x₀ ∈ E₀) (hy' : y₀ ∈ E₀) (hd : Disjoint (uIoc x y) (uIoc x₀ y₀)) :
    Disjoint (uIoc (F x) (F y)) (uIoc (F x₀) (F y₀)) := by
  rw [uIoc,uIoc,Ioc_disjoint_Ioc] at hd ⊢
  have he := h (min_mem (max_mem hx hy) (max_mem hx' hy'))
    (max_mem (min_mem hx hy) (min_mem hx' hy')) hd
  rwa [h.map_min (max_mem hx hy) (max_mem hx' hy'),
    h.map_max (min_mem hx hy) (min_mem hx' hy'),
    h.map_max hx hy,h.map_max hx' hy',h.map_min hx hy,h.map_min hx' hy'] at he

end SharpPeak.Physical.Variation
end FengWangKac.Boltzmann.Continuation.Partial
