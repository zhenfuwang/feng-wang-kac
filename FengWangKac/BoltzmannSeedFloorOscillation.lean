import FengWangKac.BoltzmannSeedFloorDeficit

/-! # Finding a ball with small relative oscillation by averaging translates -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

def osc (f : Velocity → ℝ) (r : ℝ) (v : Velocity) :=
  ∫ z in closedBall (0:Velocity) (3*r), |f (v-z)-f v|

theorem average_local (hf : Density f) (ht : ∀ z : Velocity, ‖z‖ ≤ 3*r →
    Expected volume (fun v => |f (v-z)-f v|) B)
    (hr : 0 < r) : Expected volume (osc f r) ((π*4/3)*(3*r)^3*B) := by
  let D := closedBall (0:Velocity) (3*r)
  have h₁ : Expected (volume.restrict D) (fun _ => B) ((π*4/3)*(3*r)^3*B) := by
    refine ⟨integrableOn_const measure_closedBall_lt_top.ne,?_⟩
    rw [setIntegral_const,smul_eq_mul,volume_velocity_ball _ (by positivity)]
  have h₂ : Expected ((volume.restrict D).prod volume)
      (fun p : Velocity × Velocity => |f (p.2-p.1)-f p.2|) ((π*4/3)*(3*r)^3*B) := by
    refine Fisher.Temporal.joint
      (((hf.measurable.comp (measurable_snd.sub measurable_fst)).sub
        (hf.measurable.comp measurable_snd)).abs) (fun _ => abs_nonneg _) h₁ ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    have h : ‖z‖ ≤ 3*r := by simpa [D,mem_closedBall] using hz
    exact ht z h
  exact ⟨h₂.integrable.integral_prod_right,(integral_prod_symm _ h₂.integrable).symm.trans_le h₂.le⟩

theorem average (hf : Density f) (ht : TranslationBound f B) (hB : 0 ≤ B)
    (hr : 0 < r) : Expected volume (osc f r) ((π*4/3)*(3*r)^3*(3*r*B)) := by
  refine average_local hf (fun z hz => ?_) hr
  exact ⟨((hf.integrable.comp_sub_right z).sub' hf.integrable).abs,
    (ht z).trans (mul_le_mul_of_nonneg_right hz hB)⟩

theorem central (hf : LogSlice f c C a A L) (hR : 0 < R) (he : 2*moment 2 f ≤ R) :
    1/2 ≤ ∫ v in closedBall (0:Velocity) R, f v := by
  let E := closedBall (0:Velocity) R
  have hf' := hf.density
  have hi := hf'.integrable.indicator (show MeasurableSet E from measurableSet_closedBall)
  have hj := Relaxation.weight_int hf (by decide : 0 < 2)
  have h : ∀ v, R*f v ≤ R*E.indicator f v + Relaxation.weight 2 f v := by
    intro v
    by_cases hv : v ∈ E
    · rw [indicator_of_mem hv]
      exact le_add_of_nonneg_right (Relaxation.weight_nonneg hf' 2 _)
    rw [indicator_of_notMem hv,mul_zero,zero_add]
    have hv' : R < ‖v‖ := by simpa [E,mem_closedBall] using hv
    apply mul_le_mul_of_nonneg_right _ (hf'.pos v).le
    rw [bracket_sq]
    nlinarith
  have h₀ := integral_mono (hf'.integrable.const_mul R) ((hi.const_mul R).add hj) h
  simp only [Pi.add_apply] at h₀
  rw [integral_add (hi.const_mul R) hj,integral_const_mul,integral_const_mul,hf'.mass,
    integral_indicator (show MeasurableSet E from measurableSet_closedBall)] at h₀
  unfold Relaxation.moment at he
  unfold E at h₀
  apply le_of_mul_le_mul_left _ hR
  linarith only [he,h₀]

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
