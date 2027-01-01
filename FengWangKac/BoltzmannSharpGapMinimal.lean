import FengWangKac.BoltzmannSharpGapLine

/-! # A fixed sequence of finite sample sets at all scales -/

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

variable {P₀ : Set ℝ}

structure Schedule (E P : Set ℝ) (F : ℕ → Finset ℝ) : Prop where
  net : ∀ n, RightNet E (stepSize 1 n) (F n)
  valid : ∀ n, ∀ x ∈ F n, x ∈ P
  least : ∀ n, ∀ A : Finset ℝ, (∀ x ∈ A, x ∈ P) → RightNet E (stepSize 1 n) A →
    (F n).card ≤ A.card

theorem schedule (hc : IsCompact E₀) (he : E₀ ⊆ Ioi 0)
    (hd : ∀ s t : ℝ, 0 < s → s < t → ∃ x ∈ Ioo s t, x ∈ P₀) :
    ∃ F, Schedule E₀ P₀ F := by
  classical
  let Q (n k : ℕ) := ∃ A : Finset ℝ, A.card = k ∧
    (∀ x ∈ A, x ∈ P₀) ∧ RightNet E₀ (stepSize 1 n) A
  have h (n) : ∃ k, Q n k := by
    have hr := (stepSize_range one_pos n).1
    obtain ⟨A,hA⟩ := hc.elim_finite_subcover (fun i : ℝ => ball i (3*stepSize 1 n))
      (fun _ => isOpen_ball) fun i _ => mem_iUnion.mpr ⟨i,mem_ball_self (by positivity)⟩
    have hh : E₀ ⊆ ⋃ i : A, ball (i:ℝ) (3*stepSize 1 n) := by
      intro x hx
      obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hA hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩
    obtain ⟨F,_,hf,hg⟩ := select hr he hd hh
    exact ⟨F.card,F,rfl,hf,hg⟩
  choose F hf hg hh using fun n => (show Q n (Nat.find (h n)) from Nat.find_spec (h n))
  refine ⟨F,hh,hg,fun n A ha hb => ?_⟩
  rw [hf]
  exact Nat.find_min' (h n) ⟨A,rfl,ha,hb⟩

theorem Schedule.count {F : ℕ → Finset ℝ} (h : Schedule E₀ P₀ F)
    (he : E₀ ⊆ Ioi 0) (hd : ∀ s t : ℝ, 0 < s → s < t → ∃ x ∈ Ioo s t, x ∈ P₀)
    (hf : Fine E₀ θ T) (hT : 0 ≤ T) (ha : 0 < a) (hl : E₀ ⊆ Icc a T) :
    Tendsto (fun n => ((F n).card : ℝ)*(stepSize 1 n)^θ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hh⟩ := hf.covers hT ha hl (half_pos hε)
  filter_upwards [(stepSize_limit 1).eventually (gt_mem_nhds hδ)] with n hn
  have hr := (stepSize_range one_pos n).1
  obtain ⟨A,hA,hw⟩ := hh _ ⟨hr,le_of_lt hn⟩
  obtain ⟨B,hB,hp,hq⟩ := select hr he hd hw
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((h.least _ _ hp hq).trans hB)) (by positivity)) hA) (half_lt_self hε)

end Gaps
end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
