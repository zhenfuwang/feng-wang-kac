import FengWangKac.BoltzmannTiltTimeWeight

/-! # Stability of the bounded part in a Gaussian weighted supremum norm -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem WeightedGap.gain (h : WeightedGap f g (a/8) D)
    (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L) (hw : W.pair.Bounded B) (p : Pair) :
    |averagedGain W f p - averagedGain W g p| ≤ W.pair.frequency p * (2*C*D*pairBell (a/8) p) := by
  have hi := hf.bounds.gain_integrable hf.continuous.measurable hw p
  have hj := hg.bounds.gain_integrable hg.continuous.measurable hw p
  have hk : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  change |(∫ σ, W (p,σ) * outgoingMass f (p,σ) ∂surface) -
    (∫ σ, W (p,σ) * outgoingMass g (p,σ) ∂surface)| ≤ _
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hk.mul_const (2*C*D*pairBell (a/8) p))) ?_).trans_eq ?_
  · filter_upwards with σ
    rw [← mul_sub,norm_mul,Real.norm_of_nonneg (W.nonneg _),Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (W.nonneg _)
    have hu := h.pair hf.bounds hg.bounds (outgoing p σ)
    simpa only [pairBell,energy_outgoing] using hu
  rw [integral_mul_const]
  rfl

theorem WeightedGap.excess (h : WeightedGap f g (a/8) D)
    (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L)
    (hw : W.pair.Bounded B) (ha : Axial W) (p : Pair) :
    |densityExcess W f p-densityExcess W g p| ≤ 4*B*C*D*pairBell (a/8) p := by
  have hp := h.pair hf.bounds hg.bounds p
  have hn := (abs_nonneg _).trans hp
  have hg' := (h.gain hf hg hw p).trans (mul_le_mul_of_nonneg_right (hw.bound p) hn)
  have he := mul_le_mul (hw.bound p) hp (abs_nonneg _) hw.nonneg
  rw [hf.density_balance hw ha,hg.density_balance hw ha,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (W.pair.frequency_nonneg _)]
  linarith only [hg',he]

def weightMass (a : ℝ) := ∫ y, weight a y

theorem weightMass_nonneg (a : ℝ) : 0 ≤ weightMass a :=
  integral_nonneg (fun _ => (weight_pos _ _).le)

theorem WeightedGap.operator (h : WeightedGap f g (a/8) D)
    (hf : LogSlice f c C a A L) (hg : LogSlice g c C a A L) (hb : b₀.Folded)
    (hγ : VerySoft γ) (hw : W.pair.Bounded B) (ha : Axial W) (hle : ∀ z, W z ≤ full b₀ γ z)
    (x : Velocity) :
    |Boltzmann.Q W f f x - Boltzmann.Q W g g x| ≤
      4*B*C*weightMass (a/8)*D*weight (a/8) x := by
  have hi := hf.density_finite hb hle hγ x
  have hj := hg.density_finite hb hle hγ x
  have hx := hf.bounds.decay
  have hk := (weight_int (by positivity : 0 < a/8)).const_mul (4*B*C*D*weight (a/8) x)
  rw [← projection_product hf.density,← projection_product hg.density,
    ← angularProjection_eq hf.density hf.continuous ha hw,
    ← angularProjection_eq hg.density hg.continuous ha hw,
    ← densityProjection_eq,← densityProjection_eq,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hk ?_).trans_eq ?_
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    refine (h.excess hf hg hw ha (x,y)).trans_eq ?_
    rw [← weight_product,mul_assoc (4*B*C*D)]
  rw [integral_const_mul,weightMass]
  ring

end Tilt

end Matching

end FengWangKac.Boltzmann
