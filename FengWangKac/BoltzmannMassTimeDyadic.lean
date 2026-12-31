import FengWangKac.BoltzmannMassTimeStep

/-! # Dyadic scales and summable waiting times -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

def radius (n : ℕ) := (1/2:ℝ)^n

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_one (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem twice (n : ℕ) : 2*radius (n+1) = radius n := by
  unfold radius
  rw [pow_succ]
  ring

theorem radius_anti : Antitone radius := by
  intro i j h
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem radius_limit : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem span_limit (P₂ : RightPeak.Powers γ ν₀ A) :
    Tendsto (fun n => span P₂ (radius n)) atTop (𝓝 0) := by
  have hp := exponent_pos P₂
  have hh := ((radius_limit.const_mul 2).rpow_const (Or.inr hp.le)).div_const
    ((2:ℝ)^(exponent P₂)-1)
  simpa only [mul_zero,Real.zero_rpow hp.ne',zero_div] using hh

theorem choose_scale (P₂ : RightPeak.Powers γ ν₀ A)
    (hst : s < T) (hρ : 0 < ρ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, radius n < ρ ∧ s+span P₂ (radius n) ≤ T := by
  have h := (radius_limit.eventually (gt_mem_nhds hρ)).and
    ((span_limit P₂).eventually (gt_mem_nhds (sub_pos.mpr hst)))
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 h
  exact ⟨n₀,fun n h' => ⟨(hn n h').1,by linarith only [(hn n h').2]⟩⟩

theorem cover (hr : 0 < r) (hu : r ≤ 1) :
    ∃ n : ℕ, r ∈ Icc (radius (n+1)) (radius n) := by
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one hr hu
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  exact ⟨n,h₁.le,h₂⟩

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
