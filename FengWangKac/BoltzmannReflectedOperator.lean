import FengWangKac.BoltzmannSoftCancellation
import FengWangKac.BoltzmannWeakAngular

/-! # An absolutely integrable angular representation of the relative operator -/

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

def angularExcess (W : Rate) (f : Velocity → ℝ) (p : Pair) :=
  1/2 * ∫ σ, W (p,σ)*reflectedGain f p σ ∂surface

def angularProjection (W : Rate) (f : Velocity → ℝ) (v : Velocity) :=
  ∫ w, angularExcess W f (v,w) * f w

def softQ (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (v : Velocity) :=
  angularProjection (full b γ) f v * f v

theorem measurable_gainRatio (hm : Measurable f) : Measurable (gainRatio f) := by
  have hh : Measurable (product f f) := (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  exact (hh.comp continuous_outgoing.measurable).div (hh.comp measurable_fst)

theorem measurable_reflectedGain (hm : Measurable f) :
    Measurable (Function.uncurry (reflectedGain f)) :=
  ((measurable_gainRatio hm).sub measurable_const).add
    (((measurable_gainRatio hm).comp (measurable_fst.prodMk measurable_mirror_axis)).sub
      measurable_const)

theorem measurable_angularExcess (hm : Measurable f) (W : Rate) :
    Measurable (angularExcess W f) :=
  measurable_const.mul ((W.measurable.mul (measurable_reflectedGain hm)).stronglyMeasurable.integral_prod_right' (ν := surface)).measurable

theorem measurable_angularProjection (hm : Measurable f) (W : Rate) :
    Measurable (angularProjection W f) :=
  (((measurable_angularExcess hm W).mul (hm.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem angularExcess_eq (hf : PositiveDensity f) (hc : Continuous f) (ha : Axial W)
    (hi : Integrable (fun σ => W (p,σ)) surface) :
    angularExcess W f p = excess W f p := by
  have hh : Continuous (product f f) := (hc.comp continuous_fst).mul (hc.comp continuous_snd)
  apply mul_right_cancel₀ (product_pos hf p).ne'
  rw [excess_product hf,pair_mirror_identity ha hi hh,angularExcess,mul_assoc,← integral_mul_const]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_assoc,reflectedGain_eq hf]

theorem angularProjection_eq (hf : PositiveDensity f) (hc : Continuous f) (ha : Axial W)
    (hw : W.pair.Bounded K) : angularProjection W f = projection W f := by
  funext v
  unfold angularProjection projection
  exact integral_congr_ae (ae_of_all _ fun w => congrArg (· * f w)
    (angularExcess_eq hf hc ha (hw.integrable (v,w))))

def radialFactor (γ r : ℝ) := r^γ * r^2

theorem radialFactor_nonneg (γ : ℝ) (hr : 0 ≤ r) : 0 ≤ radialFactor γ r :=
  mul_nonneg (rpow_nonneg hr _) (sq_nonneg _)

theorem radialFactor_eq (γ : ℝ) (hr : 0 < r) : radialFactor γ r = r^(γ+2) := by
  rw [radialFactor,rpow_add hr,rpow_two]

end FengWangKac.Boltzmann
