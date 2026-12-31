import FengWangKac.BoltzmannHSUPovzner

/-! # Transport costs for weighted hard-sphere densities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

def first (g : Velocity → ℝ) (v : Velocity) : ℝ := g v * ‖v‖

structure Finite (f : Velocity → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ v, 0 ≤ f v
  density : Integrable f
  first_int : Integrable (first f)

def loaded (n : ℕ) (d : ℝ) (f : Velocity → ℝ) (v : Velocity) := load n d v * f v

theorem finite_base (hf : KineticBound f E) (hm : Measurable f) : Finite f :=
  ⟨hm,hf.nonneg,hf.density_int,hf.first_int⟩

theorem loaded_bound (n : ℕ) (hd : 0 ≤ d) (hf : TwoGaussians f c C a A) (v : Velocity) :
    loaded n d f v ≤ bell ((1+d/(a/2))^n * C) (a/2) v :=
  (mul_le_mul_of_nonneg_left (hf.upper v) (load_pos n hd v).le).trans
    (load_bell n hd hf.upper_pos.le hf.decay v)

theorem finite_bell (hm : Measurable f) (hp : ∀ v, 0 ≤ f v)
    (hh : ∀ v, f v ≤ bell C a v) (ha : 0 < a) : Finite f := by
  have hi : Integrable (bell C a) := (gaussian_integrable_velocity ha).const_mul C
  have hc : Integrable (fun v => bell C a v * (1+‖v‖^2)) := by
    simpa only [mul_assoc,bell,pow_one,linearEnergy] using (gaussian_power 1 ha).const_mul C
  refine ⟨hm,hp,hi.mono' hm.aestronglyMeasurable ?_,hc.mono'
    (hm.mul measurable_id.norm).aestronglyMeasurable ?_⟩
  · filter_upwards with v
    rw [Real.norm_of_nonneg (hp v)]
    exact hh v
  filter_upwards with v
  rw [first,Real.norm_of_nonneg (mul_nonneg (hp v) (norm_nonneg _))]
  exact mul_le_mul (hh v) (by nlinarith [sq_nonneg (‖v‖-1)]) (norm_nonneg _)
    ((hp v).trans (hh v))

theorem finite_loaded (n : ℕ) (hd : 0 ≤ d) (hf : TwoGaussians f c C a A)
    (hm : Measurable f) : Finite (loaded n d f) :=
  finite_bell ((load_meas n d).mul hm)
    (fun v => mul_nonneg (load_pos n hd v).le (hf.pos v).le)
    (loaded_bound n hd hf) (half_pos hf.decay)

def price (f g : Velocity → ℝ) (p : Pair) := speed p * product f g p

theorem Finite.price_pos (hf : Finite f) (hg : Finite g) (p : Pair) :
    0 ≤ price f g p :=
  mul_nonneg (speed_nonneg _) (mul_nonneg (hf.pos _) (hg.pos _))

theorem Finite.price_bound (hf : Finite f) (hg : Finite g) (p : Pair) :
    price f g p ≤ first f p.1 * g p.2 + f p.1 * first g p.2 := by
  refine (mul_le_mul_of_nonneg_right (norm_sub_le p.1 p.2)
    (mul_nonneg (hf.pos _) (hg.pos _))).trans_eq ?_
  unfold first
  ring

theorem Finite.price_int (hf : Finite f) (hg : Finite g) : Integrable (price f g) := by
  refine ((hf.first_int.mul_prod hg.density).add'' (hf.density.mul_prod hg.first_int)).mono'
    (continuous_speed.measurable.mul ((hf.meas.comp measurable_fst).mul
      (hg.meas.comp measurable_snd))).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_of_nonneg (hf.price_pos hg p)]
  exact hf.price_bound hg p

theorem Finite.integral_price (hf : Finite f) (hg : Finite g) :
    (∫ p, price f g p) ≤
      (∫ v, first f v) * (∫ w, g w) + (∫ v, f v) * ∫ w, first g w := by
  have hi := hf.first_int.mul_prod hg.density
  have hj := hf.density.mul_prod hg.first_int
  refine (integral_mono (hf.price_int hg) (hi.add'' hj) (hf.price_bound hg)).trans_eq ?_
  rw [Measure.volume_eq_prod,integral_add hi hj,integral_prod_mul,integral_prod_mul]

theorem Finite.integral_loss (hf : Finite f) (hg : Finite g) :
    (∫ v, first f v) * (∫ w, g w) - (∫ v, f v) * (∫ w, first g w) ≤
      ∫ p, price f g p := by
  have hi := hf.first_int.mul_prod hg.density
  have hj := hf.density.mul_prod hg.first_int
  rw [← integral_prod_mul (first f) g, ← integral_prod_mul f (first g), ← integral_sub hi hj]
  refine integral_mono (hi.sub hj) (hf.price_int hg) fun p => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (norm_sub_norm_le p.1 p.2)
    (mul_nonneg (hf.pos _) (hg.pos _)))
  unfold first product
  exact le_of_eq (by ring)

end FengWangKac.Boltzmann.HSU
