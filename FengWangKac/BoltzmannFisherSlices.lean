import FengWangKac.BoltzmannFisherSupport
import FengWangKac.BoltzmannLongClassical

/-! # Second derivative bounds on every positive time slice -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

theorem log_hessian (h : LogControl f L) (v : Velocity) :
    ‖fderiv ℝ (fderiv ℝ (logDensity f)) v‖ ≤ L * bracket v^2 := by
  have he : bracket v^2 = linearEnergy v := bracket_sq v
  rw [he]
  have ht : Tendsto id (𝓝[>] (linearEnergy v)) (𝓝 (linearEnergy v)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hv : 1 ≤ linearEnergy v := le_add_of_nonneg_right (sq_nonneg _)
  apply ge_of_tendsto (ht.const_mul L)
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hr := mem_Ioi.mp hR
  have h₁ := hv.trans hr.le
  have hc : Continuous linearEnergy := continuous_const.add (continuous_id.norm.pow 2)
  refine norm_fderiv_le_of_lip' ℝ (mul_nonneg h.nonneg (zero_le_one.trans h₁)) ?_
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hr)] with w hw
  exact h.variation R h₁ w (le_of_lt hw) v hr.le

theorem to_datum (hf : LogSlice f c C a A L) (hd : ContDiff ℝ 2 f) : Datum f C a L :=
  ⟨hf.density,hd,hf.bounds.upper_pos,hf.bounds.decay,hf.logControl.nonneg,
    hf.bounds.upper,hf.logControl.first,log_hessian hf.logControl⟩

theorem smooth_slice (hu : Appendix.Classical b γ u T) (ht : t ∈ Ioc 0 T) :
    ContDiff ℝ 2 (u t) := by
  obtain ⟨M,hM⟩ := hu.decay t ht
  have h := hM t ⟨le_rfl,ht.2⟩
  rw [show (2 : WithTop ENat) = 1+1 by norm_num,contDiff_succ_iff_fderiv,contDiff_one_iff_fderiv]
  exact ⟨h.smooth,by simp,h.derivative.smooth,h.derivative.derivative.continuous⟩

theorem slice (hu : Appendix.Classical b γ u T) (hq : LogSolution b γ u T c C a A L)
    (ht : t ∈ Ioc 0 T) : Datum (u t) C a L :=
  to_datum (hq.slice t ⟨ht.1.le,ht.2⟩) (smooth_slice hu ht)

end Fisher

end FengWangKac.Boltzmann
