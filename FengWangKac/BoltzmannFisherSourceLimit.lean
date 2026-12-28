import FengWangKac.BoltzmannFisherEnergyLimit
import FengWangKac.BoltzmannAppendixCollisionLimit

/-! # Continuity of the weighted first-order error in the Boltzmann equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher
namespace Approximation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}

def error (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) (r : ℝ) (v : Velocity) :=
  r*(f v-g v) - softQ b γ f v

def defect (b : Angular) (γ : ℝ) (f g : Velocity → ℝ) (r : ℝ) :=
  ∫ v, linearEnergy v * |error b γ f g r v|

theorem source_measurable (hf : LogSlice f c C a A L) (b : Angular) (γ : ℝ) :
    Measurable (softQ b γ f) :=
  (measurable_angularProjection hf.continuous.measurable _).mul hf.continuous.measurable

theorem source_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Tendsto (fun n => softQ b γ (seq n) v) atTop (𝓝 (softQ b γ f v)) := by
  have hr : RateLimit b γ (fun _ => full b γ) := ⟨fun _ _ => le_rfl,
    fun _ => tendsto_const_nhds⟩
  have he := hr.soft hb hγ hs ht v
  simpa only [fun n => Decay.collision_self b γ (hs n).density] using he

theorem energy_measurable : Measurable linearEnergy := by
  unfold linearEnergy
  fun_prop

theorem source_int (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (fun v => linearEnergy v * softQ b γ f v) := by
  refine (energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)).mono'
    (energy_measurable.mul (source_measurable hf b γ)).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  rw [norm_mul,Real.norm_of_nonneg (linearEnergy_pos v).le]
  exact mul_le_mul_of_nonneg_left (soft_majorant hf hb hγ v) (linearEnergy_pos v).le

theorem error_int (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (r : ℝ) :
    Integrable (fun v => linearEnergy v * |error b γ f g r v|) := by
  have hi := ((((energy_density hf).sub' (energy_density hg)).const_mul r).sub'
    (source_int hf hb hγ)).abs
  refine hi.congr (ae_of_all _ fun v => ?_)
  change |r*(linearEnergy v*f v - linearEnergy v*g v) - linearEnergy v*softQ b γ f v| =
    linearEnergy v * |error b γ f g r v|
  rw [error,← mul_sub,mul_left_comm r,← mul_sub,abs_mul,abs_of_pos (linearEnergy_pos v)]

end Approximation
end Fisher

end FengWangKac.Boltzmann
