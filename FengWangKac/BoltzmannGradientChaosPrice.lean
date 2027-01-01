import FengWangKac.BoltzmannGradientChaosCharge

/-! # A canonical measurable price for truncated comparison -/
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
namespace GradientChaos
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

theorem charge_bound (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) (w : Velocity) :
    Expected volume (charge γ ρ (u t) w) (ρ^(γ+1)*(1+Fisher.information f)) := by
  refine ((mass hl ht).scale (Real.rpow_nonneg hρ.le _)).mono
    (((continuous_weight γ hρ).measurable.comp (measurable_const.sub measurable_id)).mul
      (modulus_meas (hl.density _ ht) (hl.canonical_slice ht))) (nn _ _ _ _) (fun v => ?_)
  exact (le_abs_self _).trans (majorize S.soft hρ _ w v)

theorem price_bound (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    price γ ρ (u t) ≤ ρ^(γ+1)*(1+Fisher.information f) :=
  ciSup_le fun _ => (charge_bound hl ht hρ _).le

theorem priced (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) (w : Velocity) :
    Expected volume (charge γ ρ (u t) w) (price γ ρ (u t)) := by
  refine ⟨(charge_bound hl ht hρ _).integrable,?_⟩
  have hb : BddAbove (range fun n => ∫ v, charge γ ρ (u t) (denseSeq Velocity n) v) :=
    ⟨_,forall_mem_range.mpr fun _ => (charge_bound hl ht hρ _).le⟩
  have hc : IsClosed {w | (∫ v, charge γ ρ (u t) w v) ≤ price γ ρ (u t)} :=
    isClosed_le (continuous_charge hρ hl ht) continuous_const
  exact closure_minimal (t := {w | (∫ v, charge γ ρ (u t) w v) ≤ price γ ρ (u t)})
    (range_subset_iff.mpr fun n => le_ciSup hb n) hc (denseRange_denseSeq Velocity w)

theorem price_nn (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    0 ≤ price γ ρ (u t) :=
  (integral_nonneg (nn _ _ _ _)).trans (priced hl ht hρ 0).le

theorem price_int (hl : S.Limit φ u) (hs : 0 ≤ s) (hρ : 0 < ρ) (t : ℝ) :
    IntegrableOn (fun r => price γ ρ (u r)) (Ioc s t) := by
  refine (integrableOn_const (C := ρ^(γ+1)*(1+Fisher.information f)) measure_Ioc_lt_top.ne).mono'
    (measurable hl hρ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have h := hs.trans hr.1.le
  rw [Real.norm_of_nonneg (price_nn hl h hρ)]
  exact price_bound hl h hρ

theorem cost (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ) :
    Cost γ ρ (u t) (price γ ρ (u t)) := by
  intro w
  refine (expectedReflection (priced hl ht hρ w) w).mono
    ((weight_meas _ _).mul ((modulus_meas (hl.density _ ht) (hl.canonical_slice ht)).comp
      (measurable_const.sub measurable_id))) (fun z =>
        mul_nonneg (weight_nn _ _ _) (modulus_nn _ _ _)) (fun z => ?_)
  rw [charge,sub_sub_cancel]
  apply mul_le_mul_of_nonneg_right _ (modulus_nn _ _ _)
  rw [weight,regularWeight,rim]
  split
  · rename_i h
    rw [max_eq_right h]
  exact Real.rpow_nonneg (hρ.le.trans (le_max_left _ _)) _

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
