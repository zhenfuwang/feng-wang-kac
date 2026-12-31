import FengWangKac.BoltzmannCriticalTraceSum

/-! # A necessary accumulation of concentration across all dyadic scales -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem min_cost (hf : Density f) (hk : 0 < κ)
    (h : ¬ Trade f κ n m) :
    ∃ ε > (0:ℝ), ∀ W : ℕ → ℝ, (∀ i, 0 ≤ W i) →
      (∀ i, Light f (MassTime.radius i) κ (W i) n) → ∀ N : ℕ,
      ε*N ≤ initialSum W N * (totalBound κ W N)^m := by
  unfold Trade at h
  push_neg at h
  obtain ⟨ε,hε,h⟩ := h
  refine ⟨ε,hε,fun W hw hh N => ?_⟩
  have hp := one_pos.trans_le (totalBound_one κ hw N)
  have he (i : ℕ) (hi : i ∈ Finset.range N) : ε/(totalBound κ W N)^m ≤ W i := by
    have hc := pressure_sum hf hk hh i
    have hi' := (Finset.mem_range.mp hi).le
    have hb : Budget f (MassTime.radius i) κ (totalBound κ W N) :=
      fun x => (hc x).trans (totalBound_mono κ hw hi')
    by_contra! hx
    apply h _ ⟨radius_pos _,radius_one _⟩ _ (totalBound_one κ hw N) hb
    exact fun x => (hh i x).trans (mul_le_mul_of_nonneg_right hx.le
      (Real.rpow_nonneg (radius_pos _).le _))
  have hs := Finset.sum_le_sum he
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm,div_mul_eq_mul_div] at hs
  exact (div_le_iff₀ (by positivity : 0 < totalBound κ W N ^ m)).mp hs

theorem accumulation (hf : Density f) (hk : 0 < κ) (hm : 0 < m)
    (h : ¬ Trade f κ n m) :
    ∃ ε > (0:ℝ), ∀ W : ℕ → ℝ, (∀ i, 0 ≤ W i) →
      (∀ i, Light f (MassTime.radius i) κ (W i) n) → ∀ N : ℕ,
      (ε*N)^((m+1)⁻¹) ≤ totalBound κ W N := by
  obtain ⟨ε,hε,h⟩ := min_cost hf hk h
  refine ⟨ε,hε,fun W hw hh N => ?_⟩
  have hp := one_pos.trans_le (totalBound_one κ hw N)
  have h₁ : initialSum W N ≤ totalBound κ W N :=
    (le_mul_of_one_le_left (initialSum_nn hw N) (one_le_mul_of_one_le_of_one_le
      (by norm_num : (1:ℝ) ≤ 128) (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hk.le))).trans
      (le_add_of_nonneg_left zero_le_one)
  have h₂ := (h W hw hh N).trans (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ totalBound κ W N ^ m))
  rw [mul_comm (totalBound κ W N),← Real.rpow_add_one hp.ne'] at h₂
  exact (Real.rpow_le_rpow (by positivity) h₂ (by positivity : 0 ≤ (m+1)⁻¹)).trans_eq
    (Real.rpow_rpow_inv hp.le (by positivity))

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
