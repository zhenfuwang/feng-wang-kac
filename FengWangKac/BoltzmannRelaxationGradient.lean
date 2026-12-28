import FengWangKac.BoltzmannRelaxationSmoothed
import FengWangKac.BoltzmannAppendixRelative

/-! # An L1 derivative bound from Fisher information and the translation path -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

theorem gradient_bound (hf : LogSlice f c C a A L)
    (hB : Expected volume (energyDensity (amplitude f)) B) :
    Expected volume (fun v => ‖fderiv ℝ f v‖) (1+B) := by
  have hm : Expected volume f 1 := ⟨hf.density.integrable,hf.density.mass.le⟩
  refine (hm.add hB).mono ((Appendix.slice_c1 hf).continuous_fderiv le_rfl).norm.measurable
    (fun _ => norm_nonneg _) (fun v => ?_)
  rw [density_derivative hf.density.pos hf.logControl.diff,norm_smul,
    Real.norm_of_nonneg (hf.density.pos v).le,amplitude_energy hf]
  linarith only [mul_nonneg (hf.density.pos v).le
    (sq_nonneg (‖fderiv ℝ (logDensity f) v‖-2))]

theorem translate_point (hc : ContDiff ℝ 1 f) (v z : Velocity) :
    |f (v-z) - f v| ≤ ∫ s in Ioc (0:ℝ) 1, ‖z‖ * ‖fderiv ℝ f (v-s • z)‖ := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => f (v-r • z))
      (fderiv ℝ f (v-s • z) (-z)) s := by
    have he : HasDerivAt (fun r : ℝ => v-r • z) (-z) s := by
      simpa using ((hasDerivAt_id' s).smul_const z).const_sub v
    exact ((hc.differentiable le_rfl _).hasFDerivAt).comp_hasDerivAt s he
  have hg := hc.continuous_fderiv le_rfl
  have hu : Continuous (fun r : ℝ => fderiv ℝ f (v-r • z) (-z)) := by fun_prop
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hu.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,one_smul,zero_smul,sub_zero] at hh
  rw [← hh,← Real.norm_eq_abs]
  have hi : Continuous (fun s : ℝ => ‖z‖ * ‖fderiv ℝ f (v-s • z)‖) := by fun_prop
  refine norm_integral_le_of_norm_le (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun s => ?_)
  rw [mul_comm,← norm_neg z]
  exact ContinuousLinearMap.le_opNorm _ _

end Relaxation

end FengWangKac.Boltzmann
