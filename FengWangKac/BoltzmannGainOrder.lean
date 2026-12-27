import FengWangKac.BoltzmannLargeChanges

/-! # Order comparison of the averaged gain and its weighted square -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem measurable_outgoingMass (hf : Measurable f) : Measurable (outgoingMass f) :=
  (hf.comp continuous_outgoing.fst.measurable).mul
    (hf.comp continuous_outgoing.snd.measurable)

theorem measurable_averagedGain (hf : Measurable f) (W : Rate) : Measurable (averagedGain W f) :=
  (W.measurable.mul (measurable_outgoingMass hf)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_squareGain (hf : Measurable f) (W : Rate) : Measurable (squareGain W f) :=
  ((measurable_averagedGain hf W).div
    (((hf.comp measurable_fst).mul (hf.comp measurable_snd)).sqrt)).pow_const 2

theorem TwoGaussians.gain_integrable (h : TwoGaussians f c C a A) (hm : Measurable f)
    (hw : W.pair.Bounded K) (p : Pair) :
    Integrable (fun σ => W (p,σ) * outgoingMass f (p,σ)) surface := by
  refine ((hw.integrable p).mul_const (C^2*pairBell a p)).mono'
    (((W.measurable.mul (measurable_outgoingMass hm)).comp
      measurable_prodMk_left).aestronglyMeasurable) ?_
  filter_upwards with σ
  have he : 0 ≤ outgoingMass f (p,σ) := mul_nonneg (h.pos _).le (h.pos _).le
  rw [Real.norm_of_nonneg (mul_nonneg (W.nonneg _) he)]
  exact mul_le_mul_of_nonneg_left (h.outgoing_upper (p,σ)) (W.nonneg _)

theorem LogSlice.gain_mono (hf : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (hd : ∀ z, W' z ≤ W z) (p : Pair) : averagedGain W' f p ≤ averagedGain W f p :=
  integral_mono (hf.bounds.gain_integrable hf.continuous.measurable
    (Rate.bounded_of_le hw hd) p) (hf.bounds.gain_integrable hf.continuous.measurable hw p)
    (fun σ => mul_le_mul_of_nonneg_right (hd (p,σ)) (product_pos hf.density _).le)

theorem LogSlice.gainNorm_mono (hf : LogSlice f c C a A L) (hw : W.pair.Bounded K)
    (hd : ∀ z, W' z ≤ W z) (hi : Integrable (squareGain W f)) :
    Integrable (squareGain W' f) ∧ gainNorm W' f ≤ gainNorm W f := by
  have hh (p : Pair) : squareGain W' f p ≤ squareGain W f p :=
    pow_le_pow_left₀ (div_nonneg (averagedGain_nonneg W' hf.density _) (sqrt_nonneg _))
      (div_le_div_of_nonneg_right (hf.gain_mono hw hd p) (sqrt_nonneg _)) 2
  have hu := hi.mono' (measurable_squareGain hf.continuous.measurable W').aestronglyMeasurable
    (ae_of_all _ fun p => (Real.norm_of_nonneg (show 0 ≤ squareGain W' f p from
      sq_nonneg _)).le.trans (hh p))
  exact ⟨hu,Real.sqrt_le_sqrt (integral_mono hu hi hh)⟩

end FengWangKac.Boltzmann
