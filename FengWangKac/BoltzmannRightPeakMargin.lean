import FengWangKac.BoltzmannMismatchIntegrated
import FengWangKac.BoltzmannRightPeakGlobal

/-! # Uniform strict margin along a viscosity scheme -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

open Fisher

def Margin (S : Scheme b γ f) (κ : ℝ) :=
  ∀ᶠ n in atTop, ∃ Λ, SphereGap (unfolded (S.law n)) Λ ∧ (exponent γ n)^2+κ ≤ 4*Λ

theorem margin (S : Scheme b γ f) (hg : SphereGap (unfolded b) Λ)
    (hd : γ^2 < 4*Λ) : ∃ κ > (0:ℝ), Margin S κ := by
  obtain ⟨α,ha,ha'⟩ := exists_between (show γ^2/4 < Λ by linarith)
  have hp : 0 < α := lt_of_le_of_lt (by positivity) ha
  have he : 0 < tolerance b S.extra Λ α := tolerance_pos b S.extra hp ha'
  refine ⟨4*α-γ^2,by linarith,?_⟩
  filter_upwards [S.small.eventually (gt_mem_nhds he)] with n hn
  refine ⟨α,(S.adds n).unfolded_gap hg hp ha' (S.range n).1.le (le_of_lt hn),?_⟩
  have hh := exponent_range S.below n
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hh.1.le)
    (show exponent γ n + γ ≤ 0 by linarith only [hh.2,S.below])]

def gapLoss (S : Scheme b γ f) (n : ℕ) (t : ℝ) :=
  Mismatch.diss (S.law n) (exponent γ n) (S.path n t)

theorem loss_continuous (S : Scheme b γ f) (ht : 0 ≤ T) (n : ℕ) :
    ContinuousOn (gapLoss S n) (Icc 0 T) := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T ht
  exact Mismatch.diss_continuous hu (S.first_law n).folded (S.kinetic n)

theorem Margin.pay (h : Margin S κ) (hk : 0 < κ) (ht : 0 ≤ T) :
    ∀ᶠ n in atTop, (∫ t in Ioc 0 T, gapLoss S n t) ≤ 2*information f/κ := by
  filter_upwards [h] with n hn
  obtain ⟨Λ,hg,hd⟩ := hn
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T ht
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  have he := Mismatch.estimate hu hp (S.kinetic n) hg hk hd (right_mem_Icc.mpr ht)
  rw [S.initial,intervalIntegral.integral_of_le ht,integral_const_mul] at he
  exact (le_div_iff₀' hk).mpr he

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity
