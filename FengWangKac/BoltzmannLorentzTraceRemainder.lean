import FengWangKac.BoltzmannLorentzTraceContract

/-! # Removing the terminal remainder by absolute continuity -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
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

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem next_radius (κ : ℝ) (i : ℕ) :
    (MassTime.radius (i+1))^κ = (2:ℝ)^(-κ)*(MassTime.radius i)^κ := by
  have hh := twice i
  have he : MassTime.radius (i+1) = (2:ℝ)⁻¹ * MassTime.radius i := by linarith
  rw [he,Real.mul_rpow (by norm_num) (radius_pos _).le,
    Real.inv_rpow (by norm_num),Real.rpow_neg (by norm_num)]

theorem half (hk : 2 ≤ κ) : (2:ℝ)^(-κ) ≤ 1/2 := by
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by linarith : -κ ≤ -1)
  simpa only [Real.rpow_neg_one,one_div] using h

theorem uniform (hv : ∀ i, 0 ≤ V₂ i) (hk : 2 ≤ κ)
    (hh : ∀ i, U₂ i ≤ V₂ i + (2:ℝ)^(-κ)*U₂ (i+1))
    (hm : ∀ i, V₂ i ≤ M)
    (ht : Tendsto (fun i => (MassTime.radius i)^κ * U₂ i) atTop (𝓝 0)) :
    ∀ i, U₂ i ≤ 2*M := by
  let Y (i : ℕ) := (MassTime.radius i)^κ * (U₂ i-2*M)
  have hp := (hv 0).trans (hm 0)
  have hy : Monotone Y := by
    apply monotone_nat_of_le_succ
    intro i
    unfold Y
    rw [next_radius,mul_comm ((2:ℝ)^(-κ)),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (radius_pos i).le _)
    linarith only [hm i,hh i,mul_le_mul_of_nonneg_right (half hk) hp]
  intro i
  have ha : Y i ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (hy hj).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (by positivity)) (Real.rpow_nonneg (radius_pos j).le _))
  by_contra! hn
  exact ha.not_gt (mul_pos (Real.rpow_pos_of_pos (radius_pos i) κ) (sub_pos.mpr hn))

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
