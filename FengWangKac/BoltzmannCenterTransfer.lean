import FengWangKac.BoltzmannHardProjection
import FengWangKac.BoltzmannMaxwellParameters
import FengWangKac.BoltzmannMultiplicative

/-! # Passing the centered collision kernel to the product-weight entropy estimate -/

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
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

variable {g' : Velocity → ℝ}

theorem measurable_excess (hf : PositiveDensity f) (hm : Measurable f) (W : Rate) :
    Measurable (excess W f) := by
  have he : excess W f = fun p => W.pair.generator (product f f) p / product f f p := by
    funext p
    exact (eq_div_iff (product_pos hf p).ne').mpr (excess_product hf W p)
  rw [he]
  exact (pair_generator_meas W hm).div ((hm.comp measurable_fst).mul (hm.comp measurable_snd))

theorem measurable_centered (hf : PositiveDensity f) (hm : Measurable f) (W : Rate) :
    Measurable (centered W f) :=
  ((measurable_excess hf hm W).sub ((measurable_projection hf hm W).comp measurable_fst)).sub
    ((measurable_projection hf hm W).comp measurable_snd)

theorem centered_law (hi : PairIntegrable W f) (hf : PositiveDensity f) (hm : Measurable f) :
    Centered (hf.law : Measure Velocity) (centered W f) := by
  refine ⟨measurable_centered hf hm W,fun v w => centered_swap W f (w,v),?_⟩
  have hac : (hf.law : Measure Velocity) ≪ volume := withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (hi.centered_rows hf)] with v hv
  rw [PositiveDensity.integral_law]
  exact hv.2

theorem projection_weight (hf : PositiveDensity f)
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A) (hC : 0 ≤ C)
    (he : ∀ v w, |excess W f (v,w)| ≤ C * g' v * g' w) (v : Velocity) :
    |projection W f v| ≤ C * g' v * A := by
  rw [projection,← hf.integral_law (fun w => excess W f (v,w)),← Real.norm_eq_abs]
  have hh := hg.bound.scale (mul_nonneg hC (hg.nonneg v))
  refine (norm_integral_le_of_norm_le hh.integrable ?_).trans hh.le
  filter_upwards with w
  rw [Real.norm_eq_abs]
  exact he v w

theorem centered_weight (hf : PositiveDensity f)
    (hg : PowerWeight (hf.law : Measure Velocity) g' r A) (hC : 0 ≤ C)
    (he : ∀ v w, |excess W f (v,w)| ≤ C * g' v * g' w) (v w : Velocity) :
    |centered W f (v,w)| ≤ C*(1+2*A) * g' v * g' w := by
  have hA := zero_le_one.trans hg.bound_one
  have hu := projection_weight hf hg hC he
  rw [centered]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (he v w)
    (hu v))) (hu w)).trans ?_)
  have h₁ := le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg hC (hg.nonneg v)) hA) (hg.one w)
  have h₂ := le_mul_of_one_le_right
    (mul_nonneg (mul_nonneg hC (hg.nonneg w)) hA) (hg.one v)
  linarith only [h₁,h₂]

end FengWangKac.Boltzmann
