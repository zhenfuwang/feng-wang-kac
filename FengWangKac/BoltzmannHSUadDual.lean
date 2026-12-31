import FengWangKac.BoltzmannHSUacMotion

/-! # The mixed collision integral against the entropy gradient -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}

def driver (h q f : Velocity → ℝ) (x : Event) :=
  q (before x).1 * f (before x).2 * jumpAt (logDensity h) x

def unit (h : Velocity → ℝ) := charge h (amplitude h)

theorem unit_eq (hh : PositiveDensity h) (x : Event) :
    unit h x = |jumpAt (logDensity h) x| * h (before x).1 * h (before x).2 := by
  rw [unit,charge]
  conv_rhs => rw [← root_sq hh (before x).1]
  ring

theorem unit_expected (hs : Measurable h) (hh : PositiveDensity h)
    (hc : ChargeBound W h R) : Expected W.law (unit h) R := by
  apply hc (amplitude h) (Real.continuous_sqrt.measurable.comp hs) _ (root_nonneg _)
  simp only [root_sq hh]
  exact ⟨hh.integrable,hh.mass.le⟩

theorem driver_meas (hh : Measurable h) (hq : Measurable q) (hf : Measurable f) :
    Measurable (driver h q f) :=
  ((hq.comp measurable_fst.fst).mul
    (hf.comp measurable_fst.snd)).mul (jump_meas hh.log)

theorem driver_bound (hh : PositiveDensity h) (hq : ∀ v, ‖q v‖ ≤ M * h v)
    (hf : ∀ v, ‖f v‖ ≤ K * h v) (x : Event) :
    ‖driver h q f x‖ ≤ (M*K) * unit h x := by
  rw [driver,norm_mul,norm_mul,unit_eq hh,Real.norm_eq_abs (jumpAt _ _)]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul (hq _) (hf _) (norm_nonneg _) ((norm_nonneg _).trans (hq _)))
      (abs_nonneg _)).trans_eq (by ring)

theorem driver_int (hs : Measurable h) (hh : PositiveDensity h)
    (hc : ChargeBound W h R) (hq : Measurable q) (hf : Measurable f)
    (h₁ : ∀ v, ‖q v‖ ≤ M * h v) (h₂ : ∀ v, ‖f v‖ ≤ K * h v) :
    Integrable (driver h q f) W.law :=
  (((unit_expected hs hh hc).integrable).const_mul (M*K)).mono'
    (driver_meas hs hq hf).aestronglyMeasurable (ae_of_all _ (driver_bound hh h₁ h₂))

theorem driver_norm (hs : Measurable h) (hh : PositiveDensity h)
    (hc : ChargeBound W h R) (hq : ∀ v, ‖q v‖ ≤ M * h v)
    (hf : ∀ v, ‖f v‖ ≤ K * h v) (h₁ : 0 ≤ M) (h₂ : 0 ≤ K) :
    ‖∫ x, driver h q f x ∂W.law‖ ≤ M*K*R := by
  have h₃ := (unit_expected hs hh hc).scale (mul_nonneg h₁ h₂)
  exact (norm_integral_le_of_norm_le h₃.integrable
    (ae_of_all _ (driver_bound hh hq hf))).trans h₃.le

theorem driver_exchange (h q f : Velocity → ℝ) (x : Event) :
    driver h q f (exchange x) = driver h f q x := by
  simp only [driver,jumpAt,after_exchange,before_exchange,Prod.fst_swap,Prod.snd_swap]
  ring

def rateChange (q h : Velocity → ℝ) (v : Velocity) := q v ^ 2 / h v

def rateSquare (q h : Velocity → ℝ) := ∫ v, rateChange q h v

def testRate (q h : Velocity → ℝ) (v : Velocity) :=
  ‖q v‖ / amplitude h v / √(1+rateSquare q h)

theorem rate_nonneg (hh : PositiveDensity h) (q : Velocity → ℝ) (v : Velocity) :
    0 ≤ rateChange q h v := div_nonneg (sq_nonneg _) (hh.pos v).le

theorem rate_pos (hh : PositiveDensity h) (q : Velocity → ℝ) :
    0 < 1 + rateSquare q h := add_pos_of_pos_of_nonneg zero_lt_one
      (integral_nonneg (rate_nonneg hh _))

theorem test_expected (hh : PositiveDensity h) (hi : Integrable (rateChange q h)) :
    Expected volume (fun v => testRate q h v ^ 2) 1 := by
  have he (v : Velocity) : testRate q h v ^ 2 = (1 + rateSquare q h)⁻¹ * rateChange q h v := by
    rw [testRate,div_pow,div_pow,root_sq hh,Real.sq_sqrt (rate_pos hh _).le,
      Real.norm_eq_abs,sq_abs,div_eq_inv_mul,rateChange]
  simp only [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,← div_eq_inv_mul,div_le_iff₀ (rate_pos hh _),one_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem driver_score (hs : Measurable h) (hh : PositiveDensity h)
    (hc : ChargeBound W h R) (hq : Measurable q) (hi : Integrable (rateChange q h))
    (hf : ∀ v, ‖f v‖ ≤ 2 * h v) :
    ‖∫ x, driver h q f x ∂W.law‖ ≤ 2 * √(1 + rateSquare q h) * R := by
  have hm : Measurable (testRate q h) :=
    (hq.norm.div (Real.continuous_sqrt.measurable.comp hs)).div_const _
  have hn (v) : 0 ≤ testRate q h v :=
    div_nonneg (div_nonneg (norm_nonneg _) (root_nonneg _ _)) (Real.sqrt_nonneg _)
  have h₁ := (hc (testRate q h) hm (test_expected hh hi) hn).scale
    (show 0 ≤ 2 * √(1 + rateSquare q h) by positivity)
  refine (norm_integral_le_of_norm_le h₁.integrable ?_).trans h₁.le
  filter_upwards with x
  rw [driver,norm_mul,norm_mul,Real.norm_eq_abs (jumpAt _ _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)) (abs_nonneg _)).trans_eq ?_
  have hp : 0 < amplitude h (before x).1 := Real.sqrt_pos.mpr (hh.pos _)
  have hk := Real.sqrt_pos.mpr (rate_pos hh q)
  rw [charge,testRate]
  field_simp

theorem soft_test_integrable (hf : LogSlice f c C a A L) (hh : LogSlice h c₀ C₀ a₀ A₀ L₀)
    (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (fun v => entropySlope h v * softQ b γ f v) := by
  have hm := hf.continuous.measurable
  have hp := slope_test hh
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  exact (hi.const_mul _).mono'
    (hp.measurable.mul ((measurable_angularProjection hm _).mul hm)).aestronglyMeasurable
    (ae_of_all _ fun v => hp.majorant (soft_majorant hf hb hγ v))

theorem soft_driver (hf : LogSlice f c C a A L) (hh : LogSlice h c₀ C₀ a₀ A₀ L₀)
    (hb : b.Folded) (hγ : VerySoft γ) (hi : Integrable (driver h f f) (full b γ).law) :
    (∫ v, entropySlope h v * softQ b γ f v) =
      1/2 * ∫ x, driver h f f x ∂(full b γ).law := by
  have h₁ := (slope_test hh).cut_limit hf hb hγ
  have hm := driver_meas hh.continuous.measurable hf.continuous.measurable hf.continuous.measurable
  have h₂ := cutoff_integral hb hi hm
  rw [show (∫ x, driver h f f x ∂(full b γ).law) =
    ∫ x, full b γ x * driver h f f x ∂events from (full b γ).pair.law_integral _]
  refine tendsto_nhds_unique h₁ (((h₂.const_mul (1/2:ℝ))).congr' ?_)
  filter_upwards [eventually_good_cut hb] with ε he
  have heq (x : Event) :
      product f f (before x) * collisionChange (entropySlope h) x = driver h f f x := by
    simp only [product,collisionChange,entropySlope,driver,jumpAt,logDensity]
    ring
  rw [((slope_test hh).cut_weak hf he hγ).2]
  simp only [heq]
  exact congrArg ((1/2:ℝ) * ·) ((cutoff b γ ε).pair.law_integral _).symm

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
