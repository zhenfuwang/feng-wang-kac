import FengWangKac.BoltzmannHSUBarrier

/-! # A Gaussian moment uniform over all finite hard-sphere strips -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem exp_gain (x : ℝ) : exp x ≤ 1 + x * exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith only [h]

def initialCost (C a : ℝ) (v : Velocity) := bell C (a/2) v * ‖v‖^2

theorem cost_int (C : ℝ) (ha : 0 < a) : Integrable (initialCost C a) := by
  have hi := (gaussian_power 1 (half_pos ha)).const_mul C
  have hj := (gaussian_integrable_velocity (half_pos ha)).const_mul C
  refine (hi.sub hj).congr (ae_of_all _ fun v => ?_)
  simp only [initialCost,bell,Pi.sub_apply,linearEnergy,pow_one]
  ring

theorem initial_small (n : ℕ) (hd : 0 ≤ d) (hd' : d ≤ a/2)
    (hf : TwoGaussians f c C a A) (hm : Measurable f) (hkin : KineticBound f E) :
    moment n d f ≤ 1 + d * (∫ v, initialCost C a v) := by
  have hi := (cost_int C hf.decay).const_mul d
  rw [moment,← hkin.mass,← integral_const_mul,← integral_add hkin.density_int hi]
  refine integral_mono (finite_loaded n hd hf hm).density (hkin.density_int.add'' hi)
    fun v => ?_
  have hp := (hf.pos v).le
  have he : exp (d*‖v‖^2)*f v ≤ bell C (a/2) v := by
    refine (mul_le_mul_of_nonneg_left (hf.upper v) (exp_pos _).le).trans ?_
    unfold bell
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg ‖v‖)]))
      hf.upper_pos.le
  refine (mul_le_mul_of_nonneg_right ((load_exp n hd v).trans (exp_gain _)) hp).trans ?_
  unfold initialCost
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ d * ‖v‖^2)]

theorem radial_lower (n : ℕ) (hd : 0 ≤ d) (hR : 0 ≤ R) (hsmall : exp (d*R^2) ≤ 5/4)
    (hf : TwoGaussians f c C a A) (hm : Measurable f) (hkin : KineticBound f E) :
    R * moment n d f ≤ R * (5/4) + radialMoment n d f := by
  have hu := finite_loaded n hd hf hm
  have hi := hkin.density_int.const_mul (R*(5/4))
  rw [moment,radialMoment,← integral_const_mul,← mul_one (R*(5/4)),← hkin.mass,
    ← integral_const_mul,← integral_add hi hu.first_int]
  refine integral_mono (hu.density.const_mul R) (hi.add'' hu.first_int) fun v => ?_
  rcases le_total ‖v‖ R with hv|hv
  · have hv' := (load_exp n hd v).trans ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hd)).trans hsmall)
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg (hu.pos v) (norm_nonneg _))
    rw [loaded,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' hR) (hkin.nonneg _)
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hkin.nonneg v))
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hv (hu.pos v)))

def radius (K E : ℝ) := 100 * (1 + (exp K + 1) * √E)

theorem radius_pos (K E : ℝ) : 0 < radius K E := by unfold radius; positivity

theorem variation_sign (hK : GainBound K) (hn : K ≤ n) (hd : 0 ≤ d)
    (hsmall : exp (d*(radius K E)^2) ≤ 5/4)
    (hf : TwoGaussians f c C a A) (hm : Measurable f) (hkin : KineticBound f E)
    (hh : moment n d f ∈ Icc (3/2:ℝ) 2) : variation n d f ≤ 0 := by
  have hR := radius_pos K E
  have h := radial_lower n hd hR.le hsmall hf hm hkin
  have hr : radius K E / 4 ≤ radialMoment n d f := by
    linarith only [h,mul_le_mul_of_nonneg_left hh.1 hR.le]
  have hp : 0 ≤ radialMoment n d f := le_trans (by positivity) hr
  have hx := mul_le_mul_of_nonneg_right hh.2 hp
  have hy := mul_le_mul_of_nonneg_right hh.2 (sqrt_nonneg E)
  unfold radius at hr
  linarith only [hx,hy,hr,moment_deriv hK hn hd hf hm hkin,
    mul_nonneg (exp_pos K).le (sqrt_nonneg E),sqrt_nonneg E]

theorem bound_on_strip (hK : GainBound K) (hn : K ≤ n) (hd : 0 ≤ d)
    (hsmall : exp (d*(radius K E)^2) ≤ 5/4)
    (hu : HSE.Strip u T C a E) (h₀ : moment n d (u 0) ≤ 3/2) :
    ∀ t ∈ Icc 0 T, moment n d (u t) < 2 := by
  obtain ⟨c,A,hg⟩ := hu.curve
  exact no_cross hu.time (load_time n hd hu).1 (fun _ ht => (load_time n hd (hu.restrict ht)).2)
    h₀ (by norm_num) (fun t ht hh => variation_sign hK hn hd hsmall
      (hg.bounds _ ht) (hu.slice t) (hu.kinetic _ ht) hh)

def boosted (d : ℝ) (f : Velocity → ℝ) (v : Velocity) := exp (d*‖v‖^2) * f v

structure Moment (d : ℝ) (f : Velocity → ℝ) : Prop where
  integrable : Integrable (boosted d f)
  bound : (∫ v, boosted d f v) ≤ 2

theorem moment_limit (hd : 0 ≤ d) (hf : TwoGaussians f c C a A) (hm : Measurable f)
    (hh : ∀ᶠ n in atTop, moment n d f ≤ 2) : Moment d f := by
  have hl (v : Velocity) :
      Tendsto (fun n => loaded n d f v) atTop (𝓝 (boosted d f v)) :=
    (poly_limit _).mul tendsto_const_nhds
  have ht := lintegral_liminf_le (μ := volume) fun n =>
    (finite_loaded n hd hf hm).meas.ennreal_ofReal
  have h (n) := ofReal_integral_eq_lintegral_ofReal (finite_loaded n hd hf hm).density
    (ae_of_all _ (finite_loaded n hd hf hm).pos)
  have hb : (∫⁻ v, ENNReal.ofReal (boosted d f v)) ≤ ENNReal.ofReal 2 := by
    refine le_trans (le_of_eq (lintegral_congr fun v =>
      (ENNReal.tendsto_ofReal (hl v)).liminf_eq.symm)) (ht.trans ?_)
    refine liminf_le_of_le (h := fun b h' => ?_)
    obtain ⟨n,hn,hn'⟩ := (h'.and hh).exists
    exact hn.trans ((h n).symm.trans_le (ENNReal.ofReal_le_ofReal hn'))
  have hp : 0 ≤ᵐ[volume] boosted d f :=
    ae_of_all _ fun v => mul_nonneg (exp_pos _).le (hf.pos v).le
  have hi : Integrable (boosted d f) :=
    ⟨(show Measurable (boosted d f) by unfold boosted; fun_prop).aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal hp).mpr (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hp).trans_le hb)⟩

theorem uniform_moment (hf : TwoGaussians f c C a A) (E : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) (a/2), ∀ C' a' T u, HSE.Strip u T C' a' E → u 0 = f →
      ∀ t ∈ Icc 0 T, Moment d (u t) := by
  obtain ⟨K,_,hK⟩ := load_angular
  have hR := radius_pos K E
  have hL : 0 < log (5/4) := log_pos (by norm_num)
  let Z := ∫ v, initialCost C a v
  let d := min (a/2) (min ((1/2)/(1+|Z|)) (log (5/4)/(radius K E)^2))
  have ha := hf.decay
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : d ≤ a/2 := min_le_left _ _
  have hd₂ : d ≤ (1/2)/(1+|Z|) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hd₃ : d ≤ log (5/4)/(radius K E)^2 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have he : exp (d*(radius K E)^2) ≤ 5/4 := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ) < 5/4)] using
      Real.exp_le_exp.mpr ((le_div_iff₀ (by positivity)).mp hd₃)
  refine ⟨d,⟨hd,hd₁⟩,fun C' a' T u hu heq t ht => ?_⟩
  obtain ⟨_,_,hg⟩ := hu.curve
  apply moment_limit hd.le (hg.bounds _ ht) (hu.slice t)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop K)] with n hn
  suffices h : moment n d (u 0) ≤ 3/2 from
    (bound_on_strip hK hn hd.le he hu h t ht).le
  have hm := hu.slice 0
  have hkin := hu.kinetic 0 (left_mem_Icc.mpr hu.time)
  rw [heq] at hm hkin ⊢
  apply (initial_small n hd.le hd₁ hf hm hkin).trans
  change 1 + d * Z ≤ 3/2
  linarith only [hd,(le_div_iff₀ (by positivity)).mp hd₂,
    mul_le_mul_of_nonneg_left (le_abs_self Z) hd.le]

end FengWangKac.Boltzmann.HSU
