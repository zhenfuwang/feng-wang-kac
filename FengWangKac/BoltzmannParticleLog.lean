import FengWangKac.BoltzmannHighCost

/-! # Dropping the nonpositive entropy contribution of a symmetric particle jump -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {p : Pair} {z : Event}

theorem logJump_move {x y r d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 < x → 0 < y)
    (hr : 0 < r) (h : -log r ≤ d) :
    logJump x y r ≤ y - x + x*d := by
  rcases hx.eq_or_lt with hx|hx
  · simpa [logJump,← hx] using hy
  have hp := div_pos (hs hx) hx
  rw [logJump,Real.log_div hp.ne' hr.ne']
  have hm := mul_le_mul_of_nonneg_left (show log (y/x) - log r ≤ y/x - 1 + d by
    linarith only [Real.log_le_sub_one_of_pos hp,h]) hx.le
  rwa [mul_add,mul_sub x (y/x),mul_div_cancel₀ _ hx.ne',mul_one] at hm

theorem Jump.Bounded.frequency_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {J : Jump μ} {g : α → ℝ} (hb : J.Bounded L) (hg : Integrable g μ) :
    Integrable (fun u => J.frequency u * g u) μ := by
  refine (hg.norm.const_mul L).mono' (J.frequency_meas.aestronglyMeasurable.mul hg.1) ?_
  filter_upwards with u
  rw [norm_mul,Real.norm_of_nonneg (J.frequency_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hb.bound _) (norm_nonneg _)

theorem TwoGaussians.logCharge_integrable (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f)) (i j : Fin n) :
    Integrable (fun V => F V * logCharge c C A (extract i j V)) := by
  have hi := (hF.integrable_left.mul_const (logAmplitude c C)).add''
    ((h.kinetic_integrable hf hF).mul_const (2*A))
  have hm : Measurable (fun V => logCharge c C A (extract i j V)) :=
    measurable_const.add (measurable_const.mul
      (continuous_energy.comp (continuous_extract i j)).measurable)
  refine hi.mono' (hF.integrable_left.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards [hF.nonneg] with V hv
  have hn : 0 ≤ logCharge c C A (extract i j V) :=
    add_nonneg (abs_nonneg _) (mul_nonneg h.exponent.le (energy_nonneg _))
  rw [Real.norm_of_nonneg (mul_nonneg hv hn),logCharge,mul_add]
  refine add_le_add le_rfl ?_
  have he := mul_le_mul_of_nonneg_left (pair_kinetic V i j) (mul_nonneg hv h.exponent.le)
  linarith only [he]

theorem TwoGaussians.logPair_charge (h : TwoGaussians f c C a A)
    (hf : PositiveDensity f) (hF : EntropyPair F (tensorDensity f))
    (hw : W.pair.Bounded L) (hij : i ≠ j) (hi : LogFinite W F f hij) :
    let g := fun V => W.pair.frequency (extract i j V) * (F V * logCharge c C A (extract i j V))
    Integrable g ∧ logPair W F (tensorDensity f) i j ≤ ∫ V, g V := by
  let J := W.particle hij
  let G := fun V => F V * logCharge c C A (extract i j V)
  have hG : Integrable G := h.logCharge_integrable hf hF i j
  have hb : J.Bounded L := W.bounded_particle hij hw
  have hu := hF.integrable_left
  have hm := hb.move hu
  have hs := hb.source hG
  refine ⟨hb.frequency_mul hG,?_⟩
  rw [logPair_eq W _ _ hij]
  refine (integral_mono_ae hi.integrable (hm.add'' hs) ?_).trans_eq ?_
  · filter_upwards [J.ae_first hF.nonneg,J.ae_target hF.nonneg,hi.support] with z hx hy hz
    rw [logFlux_eq W hf hij]
    exact logJump_move hx hy hz (gainRatio_pos hf _) (h.negative_log_gain hf (event i j z))
  rw [integral_add hm hs]
  unfold Jump.move
  rw [integral_sub (hb.target hu) (hb.source hu),
    hb.target_integral hu,hb.source_integral hu,sub_self,zero_add,hb.source_integral hG]
  rfl

end FengWangKac.Boltzmann
