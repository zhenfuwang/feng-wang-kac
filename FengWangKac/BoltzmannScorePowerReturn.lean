import FengWangKac.BoltzmannScorePowerArc

/-! # A normalized angular interval attached to the outgoing velocity -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def target (k : ℕ) (ν₀ : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  bracket x ^ k * f x * (magnitude f x)^2 * (magnitude f x)^ν₀

theorem target_nn (hf : PositiveDensity f) (k : ℕ) (ν₀ : ℝ) (x : Velocity) :
    0 ≤ target k ν₀ f x := by
  have := hf.pos x
  have := bracket_pos x
  unfold target magnitude
  positivity

theorem mag_cont (hf : LogSlice f c C a A L) : Continuous (magnitude f) :=
  (logGradient_cont hf).norm

theorem target_meas (hf : LogSlice f c C a A L) (k : ℕ) (ν₀ : ℝ) :
    Measurable (target k ν₀ f) := by
  have h := (mag_cont hf).measurable
  exact (((((show Continuous bracket by unfold bracket; fun_prop).pow k).measurable.mul hf.continuous.measurable).mul
    (h.pow_const 2)).mul (h.pow_const ν₀))

def duration (T : ℝ) (f : Velocity → ℝ) (x : Velocity) := 2*T/magnitude f x

def invoice (k : ℕ) (ν₀ T : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  (Ioc 0 (duration T f x)).indicator fun _ => target k ν₀ f x / duration T f x

theorem invoice_nn (hf : PositiveDensity f) (hT : 0 < T) (k : ℕ)
    (ν₀ : ℝ) (x : Velocity) (s : ℝ) : 0 ≤ invoice k ν₀ T f x s :=
  indicator_nonneg (fun _ _ => div_nonneg (target_nn hf _ _ _)
    (div_nonneg (by positivity) (norm_nonneg _))) _

theorem invoice_meas (hf : LogSlice f c C a A L) (k : ℕ) (ν₀ T : ℝ) :
    Measurable (Function.uncurry (invoice k ν₀ T f)) := by
  have hd : Measurable (duration T f) := measurable_const.div (mag_cont hf).measurable
  let B := {p : Velocity × ℝ | 0 < p.2 ∧ p.2 ≤ duration T f p.1}
  have hb : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hd.comp measurable_fst))
  exact (((target_meas hf k ν₀).div hd).comp measurable_fst).indicator hb

theorem invoice_expected (hf : PositiveDensity f) (hT : 0 < T)
    (k : ℕ) (ν₀ : ℝ) (x : Velocity) :
    Expected volume (invoice k ν₀ T f x) (target k ν₀ f x) := by
  have hd : 0 ≤ duration T f x := div_nonneg (by positivity) (norm_nonneg _)
  refine ⟨(integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc,?_⟩
  rw [invoice,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le hd,
    smul_eq_mul,sub_zero]
  rcases hd.eq_or_lt with h|h
  · rw [← h,zero_mul]
    exact target_nn hf _ _ _
  rw [mul_div_cancel₀ _ h.ne']

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
