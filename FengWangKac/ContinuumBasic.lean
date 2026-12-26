import FengWangKac.LandauMoments

/-!
# The unweighted pair form for the Landau relative score

The cross product removes the longitudinal component of a score
difference. Before restoring the Coulomb denominator, the pair form
has a lower bound by the relative Fisher information. We keep the
centering conditions separate from the growth and integrability data.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

/-- Velocity score of a density relative to the stationary Maxwellian. -/
def maxwellianScore (f : Velocity → ℝ) :=
  logGradient (fun v => f v / maxwellian v)

/-- Relative Fisher information integrand. -/
def continuumFisherDensity (f : Velocity → ℝ) (v : Velocity) :=
  ‖maxwellianScore f v‖ ^ 2 * f v

/-- Pair integrand before division by the cubed relative speed. -/
def continuumPairDensity (f : Velocity → ℝ) (x : Velocity × Velocity) :=
  ‖cross (x.1 - x.2) (maxwellianScore f x.1 - maxwellianScore f x.2)‖ ^ 2 * f x.1 * f x.2

theorem continuumPairDensity_eq (f : Velocity → ℝ) (v w : Velocity) :
    continuumPairDensity f (v,w) =
      (‖v - w‖ ^ 2 * ‖maxwellianScore f v - maxwellianScore f w‖ ^ 2 -
        ⟪v - w,maxwellianScore f v - maxwellianScore f w⟫_ℝ ^ 2) * f v * f w :=
  by simp only [continuumPairDensity,cross_norm_sq]

namespace Continuum

/-- Polynomial bounds used throughout the pair integral argument. -/
structure Data (f : Velocity → ℝ) (p : Velocity → Velocity) (D : ℝ) : Prop where
  density : Continuous f
  pos : ∀ v, 0 < f v
  score : Continuous p
  constant : 0 < D
  growth : ∀ v, ‖p v‖ ≤ D * bracket v
  fourth : Integrable (fun v => bracket v ^ 4 * f v)

/-- Orthogonality to translations and dilations. -/
structure Centered (f : Velocity → ℝ) (p : Velocity → Velocity) : Prop where
  velocity : (∫ v, f v • v) = 0
  score : (∫ v, f v • p v) = 0
  trace : (∫ v, ⟪v,p v⟫_ℝ * f v) = 0

variable {f : Velocity → ℝ} {p : Velocity → Velocity} {D : ℝ}

theorem Data.integrable_weighted (h : Data f p D) {q : ℕ} (hq : q ≤ 4)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Velocity → E} {M : ℝ} (hc : Continuous g)
    (hb : ∀ v, ‖g v‖ ≤ M * bracket v ^ q) : Integrable (fun v => f v • g v) := by
  have hM : 0 ≤ M := by
    have h0 := (norm_nonneg _).trans (hb 0)
    simpa [bracket] using h0
  refine (h.fourth.const_mul M).mono' (h.density.smul hc).aestronglyMeasurable ?_
  filter_upwards with v
  rw [norm_smul,Real.norm_of_nonneg (h.pos _).le,← mul_assoc,mul_comm (f v)]
  exact mul_le_mul_of_nonneg_right ((hb v).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (bracket_ge_one _) hq) hM)) (h.pos _).le

theorem Data.integrable_mul (h : Data f p D) {q : ℕ} (hq : q ≤ 4)
    {g : Velocity → ℝ} {M : ℝ} (hc : Continuous g)
    (hb : ∀ v, ‖g v‖ ≤ M * bracket v ^ q) : Integrable (fun v => g v * f v) := by
  simpa only [smul_eq_mul,mul_comm] using h.integrable_weighted hq hc hb

theorem Data.velocity_int (h : Data f p D) : Integrable (fun v => f v • v) := by
  apply h.integrable_weighted (by decide : 1 ≤ 4) continuous_id (M := 1)
  simpa only [id_eq,pow_one,one_mul] using norm_le_bracket

theorem Data.score_int (h : Data f p D) : Integrable (fun v => f v • p v) := by
  apply h.integrable_weighted (by decide : 1 ≤ 4) h.score (M := D)
  simpa only [pow_one] using h.growth

theorem Data.trace_int (h : Data f p D) :
    Integrable (fun v => ⟪v,p v⟫_ℝ * f v) := by
  refine h.integrable_mul (by decide : 2 ≤ 4) (continuous_id.inner h.score) (M := D) ?_
  intro v
  rw [Real.norm_eq_abs]
  have hD := h.constant
  have hb := bracket_pos v
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (norm_le_bracket v) (h.growth v)
    (norm_nonneg _) hb.le).trans_eq (by ring))

theorem Data.fisher_int (h : Data f p D) : Integrable (fun v => ‖p v‖ ^ 2 * f v) := by
  refine h.integrable_mul (by decide : 2 ≤ 4) (h.score.norm.pow 2) (M := D ^ 2) ?_
  intro v
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.growth _) _

end Continuum

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ}

theorem ClassicalInputs.continuum_data (h : ClassicalInputs a b u) {t : ℝ} (ht : 0 < t) :
    Continuum.Data (u t) (maxwellianScore (u t)) (b.G + 1) := by
  have hf := h.flux t ht
  have hG := hf.gradient_nonneg
  have hd := (h.space t ht).differentiable (by norm_num)
  have he : maxwellianScore (u t) = fun v => logGradient (u t) v + v :=
    funext fun v => logGradient_maxwellian_ratio hd (h.pos t ht.le) v
  rw [he]
  refine ⟨hd.continuous,h.pos t ht.le,hf.diff.continuous.add continuous_id,by positivity,?_,?_⟩
  · intro v
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.gradient _) (norm_le_bracket _))
  · obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
    have hw := (hp u h t ht.le).fluxWeight hl hL
    have hc : Continuous (fun v : Velocity => bracket v ^ 4) := by
      simp only [show (4 : ℕ) = 2 * 2 from rfl,pow_mul,bracket_sq]
      fun_prop
    refine (integrable_entropyEnvelope hw.pos 1 (L * exp (l / 3) / (l / 3))).mono'
      (hc.mul hd.continuous).aestronglyMeasurable ?_
    filter_upwards [hw.bound] with v hv
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ bracket v ^ 4),entropyEnvelope,one_mul]
    exact le_trans (le_of_eq (by ring :
      bracket v ^ 4 * ‖u t v‖ = bracket v ^ 2 * (‖u t v‖ * bracket v ^ 2)))
      (mul_le_mul_of_nonneg_left hv (sq_nonneg _))

end FengWangKac
