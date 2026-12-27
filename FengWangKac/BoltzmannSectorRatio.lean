import FengWangKac.BoltzmannReference
import FengWangKac.SharpCommonMean

/-! # Control of the likelihood on an invariant bounded region -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}
variable {S : Set (Configuration n)} {d R : ℝ} {X Y : ℝ → State n}
  {U : ℝ → Configuration n → ℝ}
variable {u : ℝ → Velocity → ℝ} {A : Velocity → ℝ} {k : Fin n}

theorem bounded_mean (hf : PositiveDensity f) (hx : AEStronglyMeasurable F volume)
    (hb : ∀ᵐ V ∂volume, ‖likelihood F (tensorDensity f) V‖ ≤ C)
    (k : Fin n) (ha : Integrable (fun v => A v * f v)) :
    Integrable (fun V => F V * A (V k)) := by
  have hm : AEStronglyMeasurable (likelihood F (tensorDensity f)) volume :=
    (hx.aemeasurable.div (tensorDensity_integrable hf.integrable).aemeasurable).aestronglyMeasurable
  refine (((Sharp.Common.label_integral hf k ha).1).bdd_mul' hm hb).congr ?_
  filter_upwards with V
  rw [likelihood,mul_comm (A _),← mul_assoc,div_mul_cancel₀ _ (tensorDensity_pos hf.pos V).ne']

namespace Sector

theorem ratio_bound (hs : Sector S R) (hf : PositiveDensity f)
    (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C) (hx : Band volume S d M F) :
    ∀ᵐ V ∂volume, ‖likelihood F (tensorDensity f) V‖ ≤ M / exp (-(n*C)) := by
  filter_upwards [hx.bounds,hx.nonneg] with V hv hp
  rw [likelihood,Real.norm_of_nonneg (div_nonneg hp (tensorDensity_pos hf.pos V).le)]
  have hM := hx.floor.le.trans hx.order
  by_cases hV : V ∈ S
  · exact div_le_div₀ hM (hv.1 hV).2 (exp_pos _) (tensor_floor hs hf hb hV).1
  rw [hv.2 hV,zero_div]
  exact div_nonneg hM (exp_pos _).le

theorem log_ratio_L2 (hs : Sector S R) (hf : PositiveDensity f)
    (hb : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ C) (hx : Band volume S d M F) :
    MemLp (fun V => log (likelihood F (tensorDensity f) V)) 2 :=
  ((hx.log_memLp hs.measurable hs.finite).sub (localLog_L2 hs hf hb)).ae_eq
    (log_ratio_ae hx (tensorDensity_pos hf.pos))

theorem support (hs : Sector S R) (hx : Band volume S d M F)
    (W : Rate) (h : i ≠ j) :
    ∀ᵐ z ∂(W.particle h).law, 0 < F z.1 → 0 < F ((W.particle h).target z) := by
  filter_upwards [(W.particle h).ae_first hx.bounds,(W.particle h).ae_target hx.bounds]
    with z ha hb
  intro hp
  have hv : z.1 ∈ S := by
    by_contra he
    exact hp.ne' (ha.2 he)
  have ht : (W.particle h).target z ∈ S := by
    rw [Rate.particle_target]
    exact (hs.invariant _ _ _ _).mpr hv
  exact hx.floor.trans_le (hb.1 ht).1

theorem bounded_observable (hs : Sector S R) (hx : Band volume S d M F)
    (ha : Measurable A) (hb : ∀ v, ‖v‖ ≤ R → |A v| ≤ C) (k : Fin n) :
    Integrable (fun V => F V * A (V k)) := by
  have hm := hx.integrable hs.measurable hs.finite
  refine (hm.norm.const_mul C).mono'
    (hm.1.mul (ha.comp (measurable_pi_apply k)).aestronglyMeasurable) ?_
  filter_upwards [hx.bounds] with V hv
  rw [norm_mul,mul_comm]
  by_cases h : V ∈ S
  · exact mul_le_mul_of_nonneg_right (hb _ (hs.bounded _ h k)) (norm_nonneg _)
  simp [hv.2 h]

end Sector
end FengWangKac.Boltzmann
