import FengWangKac.BoltzmannLongEnvelope

/-! # Quadratically growing observables against a Gaussian density and collision flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

structure QuadraticTest (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  measurable : Measurable ψ
  nonneg : 0 ≤ K
  bound : ∀ v, ‖ψ v‖ ≤ K*linearEnergy v

theorem energy_bell (ha : 0 < a) (C : ℝ) :
    Integrable (fun v => linearEnergy v * bell C a v) := by
  refine ((gaussian_integrable_velocity (half_pos ha)).const_mul
    (‖C‖*(1+2/a))).mono' ?_ ?_
  · exact (show Continuous (fun v => linearEnergy v * bell C a v) by
      unfold linearEnergy bell; fun_prop).aestronglyMeasurable
  filter_upwards with v
  have hh := pairBell_size ha (v,0)
  simp only [pairBell,pairSize,energy,norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,add_zero] at hh
  rw [bell,norm_mul,norm_mul,Real.norm_of_nonneg (linearEnergy_pos v).le,
    Real.norm_of_nonneg (exp_pos _).le]
  unfold linearEnergy
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg C)]

theorem energy_density (hf : LogSlice f c C a A L) :
    Integrable (fun v => linearEnergy v * f v) := by
  simpa only [linearEnergy,add_mul,one_mul] using
    (show Integrable (fun v => f v + ‖v‖^2*f v) from
      hf.density.integrable.add (energy_int hf.density hf.bounds))

theorem QuadraticTest.integrable (h : QuadraticTest ψ K) (hf : LogSlice f c C a A L) :
    Integrable (fun v => ψ v*f v) := by
  refine ((energy_density hf).const_mul K).mono'
    (h.measurable.mul hf.continuous.measurable).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (hf.density.pos v).le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound v) (hf.density.pos v).le

theorem QuadraticTest.majorant (h : QuadraticTest ψ K) {y : ℝ}
    (hy : ‖y‖ ≤ bell C a v) :
    ‖ψ v * y‖ ≤ K * (linearEnergy v * bell C a v) := by
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (h.bound v) hy (norm_nonneg _) (mul_nonneg h.nonneg (linearEnergy_pos v).le)

theorem QuadraticTest.cut_limit (h : QuadraticTest ψ K) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    Tendsto (fun ε => ∫ v, ψ v * Q (cutoff b γ ε) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, ψ v * softQ b γ f v)) := by
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (hi.const_mul K) ?_
  · filter_upwards [eventually_good_cut hb] with ε he
    exact h.measurable.aestronglyMeasurable.mul
      (Q_integrable (he.part hγ).bounded hf.density.integrable hf.density.integrable).aestronglyMeasurable
  · filter_upwards [eventually_good_cut hb] with ε he
    exact ae_of_all _ fun v => h.majorant (cut_majorant hf he hγ v)
  exact ae_of_all _ fun v => (Packets.cutoff_Q_limit hf hb hγ v).const_mul _

end LongTime

end FengWangKac.Boltzmann
