import FengWangKac.BoltzmannHSUTransport

/-! # Weak form for arbitrary polynomial degrees by elastic reversal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def released (n : ℕ) (d : ℝ) (f : Velocity → ℝ) (e : Event) : ℝ :=
  load n d (after e).1 * price f f (before e)

theorem released_int (n : ℕ) (hd : 0 ≤ d) (hf : TwoGaussians f c C a A)
    (hm : Measurable f) : Integrable (released n d f) events := by
  have hu := finite_loaded n hd hf hm
  have hi := (hu.price_int hu).comp_fst surface
  have hp : Measurable (price f f) :=
    continuous_speed.measurable.mul ((hm.comp measurable_fst).mul (hm.comp measurable_snd))
  refine hi.mono' (((load_meas n d).comp (measurable_fst.comp
    continuous_outgoing.measurable)).mul (hp.comp measurable_fst)).aestronglyMeasurable ?_
  filter_upwards with e
  have hh : 0 ≤ price f f (before e) :=
    mul_nonneg (speed_nonneg _) (mul_nonneg (hf.pos _).le (hf.pos _).le)
  rw [released,Real.norm_of_nonneg (mul_nonneg (load_pos _ hd _).le hh)]
  refine (mul_le_mul_of_nonneg_right ((load_out n hd e.1 e.2).trans (load_pair n hd e.1))
    hh).trans_eq ?_
  simp only [before,price,product,loaded]
  ring

def paid (n : ℕ) (d : ℝ) (f : Velocity → ℝ) (e : Event) : ℝ :=
  price (loaded n d f) f (before e)

theorem price_weak (n : ℕ) (hd : 0 ≤ d) (hf : TwoGaussians f c C a A)
    (hm : Measurable f) (hkin : KineticBound f E) :
    (∫ v, load n d v * Q sphereRate f f v) =
      (4*π)⁻¹ * (∫ e, released n d f e ∂events) - ∫ p, price (loaded n d f) f p := by
  have hi := released_int n hd hf hm
  have hj : Integrable (fun e => released n d f (reversal e)) events :=
    reversal_preserving.integrable_comp_of_integrable hi
  have hk := (finite_loaded n hd hf hm).price_int (finite_base hkin hm)
  have hl : Integrable (paid n d f) events := hk.comp_fst surface
  have he : (∫ e, released n d f (reversal e) ∂events) =
      ∫ e, released n d f e ∂events := reversal_preserving.integral_comp' _
  have ha : (∫ e, paid n d f e ∂events) = 4*π * ∫ p, price (loaded n d f) f p := by
    rw [integral_prod _ hl]
    simp only [paid,before,integral_const,surface_mass,smul_eq_mul,integral_const_mul]
  have hg : (∫ v, load n d v * Q sphereRate f f v) =
      (4*π)⁻¹ * ∫ e, (released n d f (reversal e) - paid n d f e) ∂events := by
    have hdif : Integrable (fun e => released n d f (reversal e) - paid n d f e) events := hj.sub hl
    rw [integral_prod _ hdif, Measure.volume_eq_prod, integral_prod _ hdif.integral_prod_left,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with v
    rw [Q_eq,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    rw [← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [released,before_reverse,after_reverse]
    simp only [paid,price,loaded,before,after,speed_outgoing,sphereRate,hardSphere_rate,product,div_eq_mul_inv]
    ring
  rw [hg,integral_sub hj hl,he,ha,mul_sub,inv_mul_cancel_left₀ (by positivity)]

/-- Angular gain constant independent of the solution, polynomial degree
and Gaussian exponent. -/
def GainBound (K : ℝ) : Prop :=
  ∀ n : ℕ, K ≤ n → ∀ a ≥ (0:ℝ), ∀ p : Pair,
    (∫ σ, load n a (outgoing p σ).1 ∂surface) ≤
      4*π*(exp K + load n a p.1 * load n a p.2 / 16)

theorem gain_price (hK : GainBound K) (hn : K ≤ n) (hd : 0 ≤ d)
    (hf : TwoGaussians f c C a A) (hm : Measurable f) (hkin : KineticBound f E) :
    (4*π)⁻¹ * (∫ e, released n d f e ∂events) ≤
      exp K * (∫ p, price f f p) + (∫ p, price (loaded n d f) (loaded n d f) p) / 16 := by
  have hi := released_int n hd hf hm
  have hb := finite_base hkin hm
  have hg := finite_loaded n hd hf hm
  have hj := (hb.price_int hb).const_mul (exp K)
  have hk := (hg.price_int hg).div_const 16
  rw [integral_prod _ hi,← integral_const_mul,← integral_const_mul,
    ← integral_div,← integral_add hj hk]
  refine integral_mono (hi.integral_prod_left.const_mul _) (hj.add'' hk) fun p => ?_
  simp only [released,after,before,integral_mul_const]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hK _ hn d hd p)
    (hb.price_pos hb p)) (by positivity : 0 ≤ (4*π)⁻¹)).trans_eq ?_
  rw [← mul_assoc _ (4*π*_),inv_mul_cancel_left₀ (by positivity)]
  unfold price product loaded
  ring

def moment (n : ℕ) (d : ℝ) (f : Velocity → ℝ) := ∫ v, loaded n d f v
def radialMoment (n : ℕ) (d : ℝ) (f : Velocity → ℝ) := ∫ v, first (loaded n d f) v
def variation (n : ℕ) (d : ℝ) (f : Velocity → ℝ) := ∫ v, load n d v * Q sphereRate f f v

theorem moment_deriv (hK : GainBound K) (hn : K ≤ n) (hd : 0 ≤ d)
    (hf : TwoGaussians f c C a A) (hm : Measurable f) (hkin : KineticBound f E) :
    variation n d f ≤ exp K * (2 * √E) + moment n d f * radialMoment n d f / 8 -
      (radialMoment n d f - moment n d f * √E) := by
  have hb := finite_base hkin hm
  have hg := finite_loaded n hd hf hm
  have hp : (∫ p, price f f p) ≤ 2 * √E := by
    have hh := hb.integral_price hb
    rw [hkin.mass] at hh
    linarith only [hh,show (∫ v, first f v) ≤ √E from hkin.first_bound]
  have hl := hg.integral_loss hb
  rw [hkin.mass] at hl
  have hL := (mul_le_mul_of_nonneg_left
    (show (∫ v, first f v) ≤ √E from hkin.first_bound) (integral_nonneg (μ := volume) hg.pos))
  rw [variation,price_weak n hd hf hm hkin,moment,radialMoment]
  linarith only [gain_price hK hn hd hf hm hkin,hg.integral_price hg,
    mul_le_mul_of_nonneg_left hp (exp_pos K).le,hl,hL]

end FengWangKac.Boltzmann.HSU
