import FengWangKac.BoltzmannLocalFisherConcentration
import FengWangKac.BoltzmannFreeConeGlobal

/-! # Large mass forces a translation gap or a larger mass at the coarser radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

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
namespace LocalFisher
open LocalMass.Interior CriticalBand Sharp.Rosenthal Appendix.Regularized
open RibbonPatch LossWindow Superlevel
variable {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}

theorem excess_local (hf : Density f) (hr : 0 < r)
    (hi : ∀ z : Velocity, ‖z‖ ≤ r →
      Expected (volume.restrict (closedBall x R)) (squareGap f z) A)
    (hm : ∀ v, (∫ w in closedBall v r, f w) ≤ π*4/3*r^3*(M/2)) :
    (∫ v in closedBall x R, Superlevel.excess M f v) ≤ 2*A := by
  let V := volume.real (closedBall (0:Velocity) r)
  have hv : V = π*4/3*r^3 := volume_velocity_ball 0 hr.le
  have hp : 0 < V := by rw [hv]; positivity
  let B := 2*A
  have h₁ : Expected (volume.restrict (closedBall (0:Velocity) r)) (fun _ => B) (V*B) :=
    ⟨integrableOn_const measure_closedBall_lt_top.ne,by rw [setIntegral_const,smul_eq_mul]⟩
  have h₂ : Expected ((volume.restrict (closedBall (0:Velocity) r)).prod
      (volume.restrict (closedBall x R))) (fun p => 2*squareGap f p.1 p.2) (V*B) := by
    refine Fisher.Temporal.joint (measurable_const.mul (square_meas hf.measurable))
      (fun _ => mul_nonneg zero_le_two (sq_nonneg _)) h₁ ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    have h : ‖z‖ ≤ r := by simpa [mem_closedBall] using hz
    exact (hi z h).scale zero_le_two
  have h₃ (v) : V*Superlevel.excess M f v ≤
      ∫ z in closedBall (0:Velocity) r, 2*squareGap f z v := by
    refine LossWindow.point hf r M v ?_
    rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall,
      volume_velocity_ball _ hr.le]
    exact hm v
  have h₄ := (integral_mono_of_nonneg
    (ae_of_all _ (fun v => mul_nonneg hp.le (excess_nn M f v)))
    h₂.integrable.integral_prod_right (ae_of_all _ h₃)).trans
      ((integral_prod_symm _ h₂.integrable).symm.trans_le h₂.le)
  rw [integral_const_mul] at h₄
  exact le_of_mul_le_mul_left h₄ hp

theorem alternative (hf : Density f) (hr : 0 < r) (hJ : 2 ≤ J) (hA : 0 < A)
    (h : A < ∫ v in closedBall x r, f v) :
    (∃ z : Velocity, ‖z‖ ≤ J*r ∧ A/4 < ∫ v in closedBall x (J*r), squareGap f z v) ∨
      ∃ y : Velocity, J^3*A/4 < ∫ v in closedBall y (J*r), f v := by
  by_contra! hh
  have hp : 0 < J := by linarith
  let M := A/2/(π*4/3*r^3)
  have hM : 0 < M := by unfold M; positivity
  have hi (z : Velocity) : Integrable (squareGap f z) := by
    have hm : Measurable (squareGap f z) := by
      have := hf.measurable
      unfold squareGap amplitude
      fun_prop
    refine ((hf.integrable.comp_sub_right z).add hf.integrable).mono'
      hm.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ squareGap f z v from sq_nonneg _)]
    change squareGap f z v ≤ f (v-z)+f v
    unfold squareGap amplitude
    nlinarith only [sq_sqrt (hf.nonneg (v-z)),sq_sqrt (hf.nonneg v),
      mul_nonneg (sqrt_nonneg (f (v-z))) (sqrt_nonneg (f v))]
  have he := excess_local (R := J*r) (x := x) (M := M) (A := A/4) hf (mul_pos hp hr)
    (fun z hz => ⟨(hi z).integrableOn,hh.1 z hz⟩)
    (fun y => (hh.2 y).trans_eq (by unfold M; have := Real.pi_pos; field_simp; norm_num))
  have hsub : closedBall x r ⊆ closedBall x (J*r) :=
    closedBall_subset_closedBall (le_mul_of_one_le_left hr.le (by linarith))
  have h₂ := (setIntegral_mono_set (excess_int hf hM.le).integrableOn
    (ae_of_all _ (excess_nn _ _)) hsub.eventuallyLE).trans he
  have h₃ := ball_excess hf hM hr x
  rw [show π*4/3*r^3*M = A/2 from mul_div_cancel₀ _ (by positivity)] at h₃
  linarith only [h₂,h₃,h]

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
