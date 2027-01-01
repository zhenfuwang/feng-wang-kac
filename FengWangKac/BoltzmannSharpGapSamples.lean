import FengWangKac.BoltzmannSharpGapHausdorff

/-! # Finite right samples chosen from prescribed open time windows -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
namespace Gaps
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
variable {E₀ : Set ℝ} {U₁ U₂ V₁ : ℝ → ℝ} {F₀ : Finset ℝ} {a₀ a₁ a₂ b₀ b₁ X₀ : ℝ}

/-- The samples approximate E from the right. Every sample has a nearby
point in E, so accumulation away from E is excluded when E is closed. -/
def RightNet (E : Set ℝ) (r : ℝ) (F : Finset ℝ) : Prop :=
  (∀ s ∈ E, ∃ x ∈ F, x ∈ Ioc s (s+7*r)) ∧
  (∀ x ∈ F, ∃ s ∈ E, x ∈ Ioc s (s+7*r))

theorem select {P : Set ℝ} (hr : 0 < r) (he : E₀ ⊆ Ioi 0)
    (hd : ∀ s t : ℝ, 0 < s → s < t → ∃ x ∈ Ioo s t, x ∈ P)
    (hc : E₀ ⊆ ⋃ i : F₀, ball (i:ℝ) (3*r)) :
    ∃ F : Finset ℝ, F.card ≤ F₀.card ∧ (∀ x ∈ F, x ∈ P) ∧ RightNet E₀ r F := by
  classical
  let U := F₀.filter fun i => ∃ s ∈ E₀, s ∈ ball i (3*r)
  have hh (i : ℝ) (hi : i ∈ U) : ∃ x ∈ Ioo (i+3*r) (i+4*r), x ∈ P := by
    obtain ⟨_,s,hs,h⟩ := Finset.mem_filter.mp hi
    rw [mem_ball,Real.dist_eq,abs_lt] at h
    exact hd _ _ (by linarith only [h.2,show 0 < s from he hs]) (by linarith)
  choose! g hg hp using hh
  have hx (i) (hi : i ∈ U) (s) (hs : s ∈ ball i (3*r)) : g i ∈ Ioc s (s+7*r) := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    have hy := hg i hi
    exact ⟨by linarith only [hs.2,hy.1],by linarith only [hs.1,hy.2]⟩
  refine ⟨U.image g,Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _)),
    ?_,?_,?_⟩
  · intro x h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact hp i hi
  · intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hs)
    have h : i.val ∈ U := Finset.mem_filter.mpr ⟨i.property,s,hs,hi⟩
    exact ⟨g i,Finset.mem_image_of_mem g h,hx i h s hi⟩
  intro x h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨_,s,hs,hs'⟩ := Finset.mem_filter.mp hi
  exact ⟨s,hs,hx i hi s hs'⟩

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
