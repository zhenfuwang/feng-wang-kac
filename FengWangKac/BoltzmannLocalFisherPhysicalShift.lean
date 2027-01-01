import FengWangKac.BoltzmannLocalFisherSmoothEnergy
import FengWangKac.BoltzmannLocalFisherPhysicalLimit

/-! # Local translation inequality for the canonical distributional gradient at every time -/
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
open Sharp.Sobolev Comparison.GradientChaos
variable {G₃ : Velocity → Velocity}

theorem smooth_translation (hc : ContDiff ℝ 1 f) (hi : Integrable (energyDensity f))
    (hz : ‖z‖ ≤ R) (he : (∫ v in closedBall x (2*R), energyDensity f v) ≤ B) :
    Expected (volume.restrict (closedBall x R)) (fun v => (f (v-z)-f v)^2) (‖z‖^2*B) := by
  let g := energyDensity f
  have hh := hc.continuous_fderiv le_rfl
  have hn (v) : 0 ≤ g v := sq_nonneg _
  let P := fun p : ℝ × Velocity => ‖z‖^2*g (p.2-p.1 • z)
  have hi' : Expected (volume.restrict (closedBall x R))
      (fun v => ∫ q in uIoc (0:ℝ) 1, P (q,v)) (‖z‖^2*B*|0-1|) := by
    refine Fisher.Temporal.interval (P := P)
      (Continuous.measurable (by unfold P g energyDensity; fun_prop))
      (fun _ => mul_nonneg (sq_nonneg _) (hn _)) ?_
    intro q hq
    rw [uIcc_of_le zero_le_one] at hq
    have hq' : ‖q • z‖ ≤ R := by
      rw [norm_smul,Real.norm_of_nonneg hq.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq.2).trans hz
    refine ⟨((hi.comp_sub_right (q • z)).const_mul _).integrableOn,?_⟩
    simp only [P,integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((shift_integral hi hn hq' x).trans he) (sq_nonneg _)
  rw [uIoc_of_le zero_le_one,show |(0:ℝ)-1| = 1 by norm_num,mul_one] at hi'
  have hm : Measurable (fun v => (f (v-z)-f v)^2) := by
    have := hc.continuous
    fun_prop
  exact hi'.mono hm (fun _ => sq_nonneg _) (fun v => translate_square hc v z)

theorem physical_shift (hf : Density f) (hg : SobolevSlice f G₃) (hr : 0 < R)
    (hz : ‖z‖ ≤ R) (x : Velocity) :
    Expected (volume.restrict (closedBall x R)) (squareGap f z)
      (‖z‖^2*(∫ v in closedBall x (4*R), field G₃ v)) := by
  let V := fun n v => (approx n (amplitude f) (v-z)-approx n (amplitude f) v)^2
  refine expected_frequently (V := V) (fun n => ?_)
    (fun _ => ae_of_all _ (fun _ => sq_nonneg _)) ?_ ?_
  · have hc := (smooth_root hf n).continuous
    have h : Continuous (V n) := by unfold V; fun_prop
    exact h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · have hp := convolve_ae (hf.rootL2.locallyIntegrable (by norm_num))
    apply ae_restrict_of_ae
    filter_upwards [hp,(measurePreserving_add_right volume (-z)).quasiMeasurePreserving.ae hp]
      with v hv hw
    simp only [← sub_eq_add_neg] at hw
    exact (hw.sub hv).pow 2
  have hn : Tendsto Sharp.Sobolev.radius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply Eventually.frequently
  filter_upwards [hn.eventually (ge_mem_nhds (by positivity : 0 < 2*R))] with n h
  have he := energy_ball hf hg h x
  rw [show 2*(2*R) = 4*R by ring] at he
  exact (smooth_translation (smooth_root hf n) (smooth_energy_int hf hg n) hz he).le

end LocalFisher
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
