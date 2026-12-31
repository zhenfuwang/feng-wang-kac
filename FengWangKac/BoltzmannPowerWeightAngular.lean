import FengWangKac.BoltzmannPowerWeightPenalty

/-! # The angular error is bounded by the same weighted integral -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
open Weighted
variable {X₀ Y₀ : ℝ}

theorem baseError_nonneg (hf : PositiveDensity f) (x : Event) : 0 ≤ baseError j₀ f x := by
  have h₁ := hf.pos (before x).1
  have h₂ := hf.pos (before x).2
  have hs := speed_nonneg (before x)
  have := allowance_pos j₀ (before x)
  unfold baseError product
  positivity

theorem baseError_meas (hf : Datum f C a L) : Measurable (baseError j₀ f) := by
  have hs := continuous_speed.measurable
  have hh := measurable_score hf
  have hp := hf.smooth.continuous.measurable
  have hw := allowance_meas j₀
  have hi : Measurable (fun p : Pair => (incoming p : Velocity)) :=
    measurable_subtype_coe.comp measurable_incoming
  have hm : Measurable (product f f) :=
    (hp.comp measurable_fst).mul (hp.comp measurable_snd)
  have hn : Measurable (squares f) :=
    ((hh.comp measurable_fst).norm.pow_const (2:ℕ)).add
      ((hh.comp measurable_snd).norm.pow_const (2:ℕ))
  have hx := ((hw.mul hs).mul hm).mul hn
  exact (hx.comp measurable_fst).mul ((hi.comp measurable_fst).sub
    (measurable_subtype_coe.comp measurable_snd)).norm

theorem baseError_bound (hf : PositiveDensity f) (b : Angular) (γ : ℝ)
    (p : Pair) (d : Direction) :
    full b γ (p,d) * baseError j₀ f (p,d) ≤
      Weighted.weightedCost f (penalty j₀) γ p * powerWeight b 1 (dot (incoming p) d) := by
  let Z := product f f p * squares f p
  have hf₁ := hf.pos p.1
  have hf₂ := hf.pos p.2
  have hz : 0 ≤ Z := by unfold Z product squares; positivity
  have hp := pairSize_pos p
  have hs := speed_nonneg p
  have he : speed p ^ γ * (allowance j₀ p * speed p) ≤ speed p ^ γ * penalty j₀ p * speed p^2 := by
    rw [mul_assoc,(penalty_speed j₀)]
  have hh := b.nonneg (dot (incoming p) d)
  refine (mul_le_mul_of_nonneg_right (full_dom b γ p d)
    (baseError_nonneg j₀ hf _)).trans ?_
  trans (speed p ^ γ * (allowance j₀ p * speed p) * Z) *
      (b (dot (incoming p) d) * ‖(incoming p:Velocity)-d‖)
  · simp only [baseError,before,Z,squares]
    exact le_of_eq (by ring)
  rw [powerWeight,Real.rpow_one,Weighted.weightedCost,mul_assoc _ (product f f p)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right he hz)
    (mul_le_mul_of_nonneg_left (chord_le_angle _ _) hh) (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (penalty_nonneg j₀ _)) (sq_nonneg _)) hz)

theorem baseError_lintegral (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (γ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (baseError j₀ f x) ∂(full b γ).law) ≤
      ENNReal.ofReal (angleMoment b 1) * ∫⁻ p, ENNReal.ofReal (Weighted.weightedCost f (penalty j₀) γ p) := by
  have hh := (full b γ).measurable.ennreal_ofReal
  have hm := (baseError_meas j₀ hf).ennreal_ofReal
  rw [Rate.law,lintegral_withDensity_eq_lintegral_mul _ hh hm]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hh.mul hm).aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  rw [mul_comm,← angular_first hb hν (incoming p),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun d => ?_
  rw [← ENNReal.ofReal_mul ((full b γ).nonneg _),
    ← ENNReal.ofReal_mul (weightedCost_nonneg hf (penalty_nonneg j₀) _ _)]
  exact ENNReal.ofReal_le_ofReal (baseError_bound j₀ hf.density b γ p d)

theorem baseError_major (hf : Datum f C a L) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) :
    Integrable (baseError j₀ f) (full b γ).law ∧
      (∫ x, baseError j₀ f x ∂(full b γ).law) ≤
        angleMoment b 1 * ∫ p, Weighted.weightedCost f (penalty j₀) γ p := by
  have hn := baseError_nonneg j₀ hf.density
  have hs := baseError_lintegral j₀ hf hb hν γ
  rw [← ofReal_integral_eq_lintegral_ofReal (cost_int j₀ hf hγ)
    (ae_of_all _ (weightedCost_nonneg hf (penalty_nonneg j₀) γ)),
    ← ENNReal.ofReal_mul (angleMoment_nonneg _ _)] at hs
  have hj : Integrable (baseError j₀ f) (full b γ).law := by
    refine ⟨(baseError_meas j₀ hf).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr (hs.trans_lt ENNReal.ofReal_lt_top)
  rw [← ofReal_integral_eq_lintegral_ofReal hj (ae_of_all _ hn)] at hs
  refine ⟨hj,?_⟩
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
  rwa [ENNReal.toReal_ofReal (integral_nonneg hn),
    ENNReal.toReal_ofReal (mul_nonneg (angleMoment_nonneg _ _)
      (integral_nonneg (weightedCost_nonneg hf (penalty_nonneg j₀) γ)))] at ht

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
