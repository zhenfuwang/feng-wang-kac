import FengWangKac.BoltzmannLorentzTraceTail

/-! # Localized weighted masses from distribution thresholds -/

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

theorem weight_meas (hf : Density f) (n : ℕ) : Measurable (Relaxation.weight n f) := by
  refine Measurable.mul ?_ hf.measurable
  have hc : Continuous (fun v : Velocity => bracket v^n) := by unfold bracket; fun_prop
  exact hc.measurable

theorem weight_nn (hf : Density f) (n : ℕ) (v : Velocity) :
    0 ≤ Relaxation.weight n f v :=
  mul_nonneg (pow_nonneg (bracket_pos _).le n) (hf.nonneg _)

theorem localize (hf : Density f) (hi : Integrable (Relaxation.weight n f))
    (hr : 0 < r) (hu : r ≤ 1) (x : Velocity) :
    (1+‖x‖)^n * LocalMass.sample (CapMass.cap r) f x ≤
    3^n * ∫ v in closedBall x r, Relaxation.weight n f v := by
  rw [LocalMass.sample,← integral_indicator measurableSet_closedBall,
    ← integral_const_mul,← integral_const_mul]
  refine integral_mono (((probe_cap hr).int hf x).const_mul _)
    ((hi.indicator measurableSet_closedBall).const_mul _) ?_
  intro v
  dsimp only
  by_cases hv : v ∈ closedBall x r
  · rw [indicator_of_mem hv,Relaxation.weight,← mul_assoc,← mul_assoc,← mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
    have ht : ‖x‖ ≤ ‖v-x‖+‖v‖ := by
      rw [norm_sub_rev]
      exact norm_le_norm_sub_add _ _
    rw [mem_closedBall,dist_eq_norm] at hv
    refine (mul_le_of_le_one_right (by positivity) (cap_mem _ _).2).trans ?_
    exact pow_le_pow_left₀ (by positivity) (by linarith [norm_le_bracket v,bracket_ge_one v]) _
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_eq_norm] at hv
  simp [cap_zero hr (lt_of_not_ge hv).le]

theorem ball (h : Quantiles F₂ L₂) (hi : Integrable F₂) (hm : Measurable F₂)
    (hn : ∀ v, 0 ≤ F₂ v) (κ : ℝ) (i : ℕ) (x : Velocity) :
    (∫ v in closedBall x (MassTime.radius i), F₂ v) ≤
    (π*4/3*ordinate κ L₂ i + remainder κ F₂ L₂ i)*(MassTime.radius i)^κ := by
  have hr := radius_pos i
  refine (LorentzTrace.layer hi hm hn (h.nn i) measure_closedBall_lt_top.ne).trans_eq ?_
  rw [volume_velocity_ball _ hr.le,ordinate,remainder,Real.rpow_sub hr,Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos hr κ
  field_simp

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
