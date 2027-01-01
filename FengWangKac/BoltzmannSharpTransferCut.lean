import FengWangKac.BoltzmannSharpTransferTranslate

/-! # Retaining the relative-speed cutoff in the inverse-square kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

def truncated (ρ : ℝ) (v : Velocity) := innerCut ρ ‖v‖ (‖v‖^(-2:ℝ))

theorem truncated_meas (ρ : ℝ) : Measurable (truncated ρ) :=
  innerCut_meas _ measurable_id.norm (measurable_id.norm.pow_const _)

theorem truncated_nn (ρ : ℝ) (v : Velocity) : 0 ≤ truncated ρ v :=
  innerCut_nn _ _ (Real.rpow_nonneg (norm_nonneg _) _)

theorem truncated_bound (hρ : 0 < ρ) :
    Expected volume (truncated ρ) (2*ρ*Morrey.price (-2)) := by
  have hr : 0 < 2*ρ := by positivity
  have hh := (Morrey.scaled_price (show VerySoft (-2) from ⟨by norm_num,le_rfl⟩) hr).scale
    (Real.rpow_nonneg hr.le (-2))
  rw [show (2*ρ)^(-2:ℝ)*((2*ρ)^3*Morrey.price (-2)) = 2*ρ*Morrey.price (-2) by
    rw [Real.rpow_neg hr.le,Real.rpow_two]; field_simp] at hh
  refine hh.mono (truncated_meas _) (truncated_nn _) (fun v => ?_)
  unfold truncated innerCut
  split
  · rename_i hv
    simpa only [mul_one,one_mul] using Morrey.local_loss hr (le_refl (1:ℝ))
      (show ‖v‖ < 2*ρ by linarith) (-2)
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (localPower_nonneg _ _)

def fee (ρ : ℝ) (g : Velocity → ℝ) (w : Velocity) :=
  ∫ z, truncated ρ z * Temporal.slope g (w-z)

theorem fee_nn (ρ : ℝ) (g : Velocity → ℝ) (w : Velocity) : 0 ≤ fee ρ g w :=
  integral_nonneg fun _ => mul_nonneg (truncated_nn _ _) (slope_nonneg _ _)

theorem fee_int (hg : LogSlice g c C a A L) (ρ : ℝ) (w : Velocity) :
    Expected volume (fun z => truncated ρ z * Temporal.slope g (w-z)) (fee ρ g w) := by
  have hi := (slopePrice_integrable hg w).integrable
  refine ⟨hi.mono' (((truncated_meas ρ).mul ((slope_continuous hg).measurable.comp
    (measurable_const.sub measurable_id))).aestronglyMeasurable) (ae_of_all _ fun z => ?_),le_rfl⟩
  rw [Real.norm_of_nonneg (mul_nonneg (truncated_nn _ _) (slope_nonneg _ _))]
  refine mul_le_mul_of_nonneg_right ?_ (slope_nonneg _ _)
  unfold truncated innerCut
  split
  · exact le_rfl
  exact Real.rpow_nonneg (norm_nonneg _) _

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
