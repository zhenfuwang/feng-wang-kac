import FengWangKac.BoltzmannSpatialMomentKernel
import FengWangKac.BoltzmannCapMassFlux

/-! # Uniform first displacement estimate using only critical mass growth -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialStart
open Fisher Fisher.Temporal Appendix.ClassicalUpgrade Comparison
open Fisher.LocalCap
open Fluctuation TimeScore

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {h : Velocity → ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}

def expense (K γ₀ : ℝ) := CapMass.budget K 2 (-(γ₀+1))

theorem expense_pos (h₀ : VerySoft γ₀) (hK : 1 ≤ K) : 0 < expense K γ₀ :=
  CapMass.budget_pos hK (by linarith only [h₀.1])

theorem kinetic (hh : Density h) (hγ : VerySoft γ) (h₀ : VerySoft γ₀)
    (hle : γ₀ ≤ γ) (hi : CapMass.Growth h 0 K 2) (hK : 1 ≤ K)
    (v : Velocity) : Expected volume (fun w => speed (v,w)^γ * speed (v,w)*h w)
      (1+expense K γ₀) := by
  have hp : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  have h₁ := SpatialMoment.inverse_bound hh hi hK (show 0 < -(γ₀+1) by linarith only [h₀.2])
    (by linarith only [h₀.1]) v
  have hm := hh.measurable
  refine (hp.add h₁).mono (by unfold speed relative; fun_prop)
    (fun w => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (speed_nonneg _))
      (hh.nonneg w)) ?_
  intro w
  have he : speed (v,w)^γ * speed (v,w) ≤ 1+‖w-v‖^(γ₀+1) := by
    rw [show speed (v,w) = ‖w-v‖ from speed_swap (w,v)]
    rcases (norm_nonneg (w-v)).eq_or_lt with h|h
    · rw [← h,mul_zero]; positivity
    rw [← Real.rpow_add_one h.ne']
    rcases le_total ‖w-v‖ 1 with hx|hx
    · exact (Real.rpow_le_rpow_of_exponent_ge h hx (by linarith)).trans
        (le_add_of_nonneg_left one_pos.le)
    exact (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [hγ.2])).trans
      (le_add_of_nonneg_right (by positivity))
  change _ ≤ h w+Interior.kernel h v (-(γ₀+1)) w
  rw [Interior.kernel,neg_neg]
  linarith only [mul_le_mul_of_nonneg_right he (hh.nonneg w)]

theorem radial_cost (hh : Density h) (hγ : VerySoft γ) (h₀ : VerySoft γ₀) (hle : γ₀ ≤ γ)
    (hi : CapMass.Growth h 0 K 2) (hK : 1 ≤ K) :
    Expected (radialPairs γ) (fun p => speed p * product h h p) (1+expense K γ₀) := by
  have hH := expense_pos h₀ hK
  rw [radial_expected,Measure.volume_eq_prod]
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  have h₀' : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  refine Temporal.joint ((continuous_speed.measurable.pow_const γ).mul
    (continuous_speed.measurable.mul hm))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg
      (speed_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))
    ((h₀'.scale (by positivity : 0 ≤ 1+expense K γ₀)).trans (mul_one _).le) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  convert (kinetic hh hγ h₀ hle hi hK v).scale (hh.nonneg v) using 1
  funext w
  simp only [product]
  ring

theorem displacement_estimate (hh : Density h) (hγ : VerySoft γ) (h₀ : VerySoft γ₀) (hle : γ₀ ≤ γ)
    (hi : CapMass.Growth h 0 K 2) (hK : 1 ≤ K)
    (hb : FirstMoment b) :
    Expected (full b γ).law (Comparison.displacement h) ((1+expense K γ₀)*moment b) := by
  have hm := displacement_meas hh.measurable
  refine sample_expected hb γ hm (displacement_nn hh) (fun s hs => ?_)
  have hx := (orbit_cost (radial_cost hh hγ h₀ hle hi hK) 0).scale hs.1.le
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hx.trans (mul_comm _ _).le).mono_ae (hm.comp hμ)
    (ae_of_all _ fun _ => displacement_nn hh _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hp : 0 ≤ product h h (before (eventAt z.2 s z.1)) :=
    mul_nonneg (hh.nonneg _) (hh.nonneg _)
  exact (mul_le_mul_of_nonneg_right (sample_shift z hz hs) hp).trans_eq
    (by rw [sample_before,mul_assoc])

end SpatialStart
end FengWangKac.Boltzmann.Continuation.Viscosity
