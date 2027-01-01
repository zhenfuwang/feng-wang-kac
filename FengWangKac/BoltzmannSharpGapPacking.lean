import FengWangKac.BoltzmannSharpGapSingular

/-! # A scale-independent sum bound for disjoint intervals -/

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

/-- The intervals (L x,x] are disjoint, with the endpoints indexed by F. -/
def Separated (F : Finset ℝ) (L : ℝ → ℝ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → x ≤ L y

theorem sum_cost (hm : MonotoneOn B₀ (Icc 0 T)) (ht : t ∈ Icc 0 T)
    (hs : Separated F₀ F) (hx : ∀ x ∈ F₀, 0 ≤ F x ∧ F x ≤ x ∧ x ≤ t)
    (hd : ∀ x ∈ F₀, (x-F x)^θ ≤ B₀ x - B₀ (F x)) :
    ∑ x ∈ F₀, (x-F x)^θ ≤ B₀ t - B₀ 0 := by
  induction F₀ using Finset.induction_on_max generalizing t with
  | h0 =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (hm ⟨le_rfl,ht.1.trans ht.2⟩ ht ht.1)
  | step y S hy ih =>
    have h := Finset.mem_insert_self y S
    obtain ⟨h₁,h₂,h₃⟩ := hx y h
    have h₄ := h₁.trans h₂
    have hs' : Separated S F := fun x hx z hz =>
      hs _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hz)
    have ht' (x) (hxs : x ∈ S) : 0 ≤ F x ∧ F x ≤ x ∧ x ≤ F y :=
      ⟨(hx x (Finset.mem_insert_of_mem hxs)).1,(hx x (Finset.mem_insert_of_mem hxs)).2.1,
        hs x (Finset.mem_insert_of_mem hxs) y h (hy x hxs)⟩
    have hi := ih (show F y ∈ Icc 0 T from ⟨h₁,h₂.trans (h₃.trans ht.2)⟩) hs' ht'
      (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert (fun h => (hy y h).false)]
    linarith only [hm ⟨h₄,h₃.trans ht.2⟩ ht h₃,hi,hd y h]

theorem Fine.packing (hf : Fine E₀ θ T) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ F₀ : Finset ℝ, ∀ F : ℝ → ℝ, Separated F₀ F →
    (∀ x ∈ F₀, 0 ≤ F x ∧ F x < x ∧ x ≤ T ∧ x ∈ E₀ ∧ x-F x ≤ δ) →
    ∑ x ∈ F₀, (x-F x)^θ ≤ ε := by
  obtain ⟨δ,hδ,V,hm,he,h⟩ := hf ε hε
  refine ⟨δ,hδ,fun S L hs hx => le_trans (sum_cost hm (right_mem_Icc.mpr hT) hs
    (fun x hxs => ⟨(hx x hxs).1,(hx x hxs).2.1.le,(hx x hxs).2.2.1⟩) ?_) he⟩
  intro x hxs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hx x hxs
  exact h _ _ h₁ h₂ h₃ h₄ h₅

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
