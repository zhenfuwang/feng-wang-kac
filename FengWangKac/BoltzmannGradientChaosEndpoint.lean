import FengWangKac.BoltzmannGradientChaosKernel

/-! # Control of all scales by a single physical endpoint potential -/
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

open PolynomialLimit WeightedEndpoint

def Finite (ν₀ : ℝ) (f : Velocity → ℝ) :=
  ∃ B, ∀ w, Expected volume (kernelValue ν₀ f w) B

theorem endpoint_nn (h : Finite ν₀ f) : 0 ≤ endpoint ν₀ f := by
  obtain ⟨B,hb⟩ := h
  have hs : BddAbove (range fun n => ∫ v, kernelValue ν₀ f (denseSeq Velocity n) v) :=
    ⟨B,forall_mem_range.mpr fun _ => (hb _).le⟩
  exact (integral_nonneg (fun _ => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (modulus_nn _ _ _))).trans (le_ciSup hs 0)

theorem domination (hl : S.Limit φ u) (ht : 0 ≤ t) (hρ : 0 < ρ)
    (hν : 0 ≤ ν₀) (hs : 0 ≤ σ₀) (he : γ+2+ν₀ = -σ₀)
    (hh : Finite ν₀ (u t)) :
    price γ ρ (u t) ≤ ρ^(-σ₀) * endpoint ν₀ (u t) := by
  obtain ⟨B,hb⟩ := hh
  have hm : BddAbove (range fun n => ∫ v, kernelValue ν₀ (u t) (denseSeq Velocity n) v) :=
    ⟨B,forall_mem_range.mpr fun _ => (hb _).le⟩
  apply ciSup_le
  intro n
  let w := denseSeq Velocity n
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_ciSup hm n) (by positivity :
    0 ≤ ρ^(-σ₀)))
  dsimp only
  rw [← integral_const_mul]
  refine integral_mono_ae (charge_bound hl ht hρ w).integrable
    ((hb w).integrable.const_mul _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) w)] with v hv
  have hx := norm_sub_pos_iff.mpr (show v ≠ w from hv)
  change regularWeight γ ρ (w-v) * modulus _ _ v ≤ ρ^(-σ₀) * (‖v-w‖^(-1-ν₀) * _)
  rw [regularWeight,norm_sub_rev,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (modulus_nn _ _ _)
  have hp := hρ.trans_le (le_max_left ρ ‖v-w‖)
  rw [show γ+1 = -σ₀ + (-1-ν₀) by linarith, Real.rpow_add hp]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hρ (le_max_left _ _) (by linarith))
    (Real.rpow_le_rpow_of_nonpos hx (le_max_right _ _) (by linarith))
    (by positivity) (by positivity)

theorem bounds (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    ∃ R > (0:ℝ), ∀ t > 0, limitCost 21 S φ t ≠ ⊤ →
      Finite ν₀ (u t) ∧ endpoint ν₀ (u t) ≤ R * WeightedEndpoint.major 0 S φ t := by
  obtain ⟨R,hR,h⟩ := UniformScore.all_bounds 0 hl hb hu
  refine ⟨2*R,by positivity,fun t ht hc => ?_⟩
  have he (w : Velocity) := kernel_estimate hb.exponent.1.le (hl.density _ ht.le)
    (hl.canonical_slice ht.le) (h t ht hc w).1 (h t ht hc w).2
  rw [mul_assoc]
  exact ⟨⟨_,he⟩,ciSup_le fun _ => (he _).le⟩

end GradientChaos
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
