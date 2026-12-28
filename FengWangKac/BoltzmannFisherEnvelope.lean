import FengWangKac.BoltzmannFisherIntegratedGap

/-! # Integrable Gaussian envelopes for singular speeds and angular weights -/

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

def envelope (a γ : ℝ) (p : Pair) := pairBell a p * (speed p)^γ

theorem measurable_envelope (a γ : ℝ) : Measurable (envelope a γ) :=
  (Real.measurable_exp.comp (measurable_const.mul continuous_energy.measurable)).mul
    (continuous_speed.measurable.pow_const γ)

theorem envelope_nonneg (a γ : ℝ) (p : Pair) : 0 ≤ envelope a γ p :=
  mul_nonneg (exp_pos _).le (Real.rpow_nonneg (speed_nonneg _) _)

theorem envelope_integrable (ha : 0 < a) (hγ : VerySoft γ) : Integrable (envelope a γ) := by
  have hp : MeasurePreserving (fun p : Pair => (p.1-p.2,p.2)) volume volume :=
    measurePreserving_sub_prod _ _
  have hi := hp.integrable_comp_of_integrable
    (hγ.localPower_integrable.mul_prod (gaussian_integrable_velocity ha))
  refine (hi.add (pairBell_integrable ha)).mono' (measurable_envelope a γ).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (envelope_nonneg _ _ _)]
  change pairBell a p * speed p ^ γ ≤
    localPower γ (p.1-p.2) * exp (-a*‖p.2‖^2) + pairBell a p
  have h : 0 ≤ pairBell a p := (exp_pos _).le
  by_cases hs : speed p < 1
  · refine le_add_of_le_of_nonneg ?_ h
    rw [localPower,indicator_of_mem (show ‖p.1-p.2‖ ∈ Iio (1:ℝ) from hs),mul_comm]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Real.rpow_nonneg (speed_nonneg p) _)
    exact mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
  refine le_add_of_nonneg_of_le (mul_nonneg (localPower_nonneg _ _) (exp_pos _).le) ?_
  exact mul_le_of_le_one_right h (Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_gt hs) hγ.nonpos)

theorem angular_integral_bound (ha : 0 < a) (hγ : VerySoft γ)
    (hm : Measurable H) (hi : ∀ e, Integrable (fun σ => H (dot e σ)) surface) :
    Integrable (fun x : Event => envelope a γ x.1 * H (cosine x.1 x.2)) events := by
  have hh := ((measurable_envelope a γ).comp measurable_fst).mul (hm.comp measurable_cosine)
  refine (integrable_prod_iff hh.aestronglyMeasurable).mpr ?_
  refine ⟨ae_of_all _ fun p => (hi (incoming p)).const_mul (envelope a γ p),?_⟩
  change Integrable (fun p => ∫ σ, ‖envelope a γ p * H (dot (incoming p) σ)‖ ∂surface)
  have he (e) : (∫ σ, ‖H (dot e σ)‖ ∂surface) = ∫ σ, ‖H (dot pole σ)‖ ∂surface :=
    angular_integral (fun z => ‖H z‖) _ _
  simp_rw [norm_mul,integral_const_mul,he]
  exact (envelope_integrable ha hγ).norm.mul_const _

end Fisher

end FengWangKac.Boltzmann
