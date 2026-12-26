import FengWangKac.SharpGeometryRayleigh

/-!
# Recovering the smallest eigenvalue by integrating directions

A ball about a minimizing direction has four-dimensional volume.
Integrating four additional powers of the fixed-direction bound on
an annulus pays for this volume, including at a singular matrix.
-/

noncomputable section
open MeasureTheory Metric Finset Real
open scoped InnerProductSpace
namespace FengWangKac.Sharp.Geometry

variable {N : ℕ} {b t : ℝ}

abbrev modes : Measure AffineMode := Measure.addHaar

def annulus : Set AffineMode := {q | 1/2 ≤ ‖q‖ ∧ ‖q‖ ≤ 2}

theorem measurable_annulus : MeasurableSet annulus := by
  exact (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_le measurable_norm measurable_const)

def directions := modes.restrict annulus

theorem observation_upper (q : AffineMode) (v : Velocity) : observation q v ≤ ‖q‖ ^ 2 := by
  have hb := bracket_pos v
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (frame v) q) 2
  rw [sq_abs,frame_norm,mul_pow] at h
  rw [observation,weight,inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (bracket_ge_one v) (by decide))
    (sq_nonneg _))

private theorem local_bound (V : Configuration N) (p q : AffineMode) :
    empirical V q ≤ 2 * empirical V p + 2 * ‖q-p‖ ^ 2 := by
  have h : ∑ i, observation q (V i) ≤ ∑ i, (2 * observation p (V i) + 2 * ‖q-p‖ ^ 2) := by
    refine sum_le_sum fun i _ => ?_
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
      (observation_upper (q-p) (V i)) zero_le_two) _)
    unfold observation
    rw [inner_sub_right]
    linarith only [mul_nonneg (weight_pos (V i)).le
      (sq_nonneg (⟪frame (V i),q⟫_ℝ - 2*⟪frame (V i),p⟫_ℝ))]
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold empirical
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg N)).trans ?_
  by_cases hn : N = 0
  · simp [hn]
  rw [add_div,mul_div_assoc,mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]

private theorem ball_subset {p : AffineMode} (hp : ‖p‖ = 1) (ht : t ≤ 1) :
    ball p (t/2) ⊆ annulus := by
  intro q hq
  rw [mem_ball,dist_eq_norm] at hq
  have h := abs_norm_sub_norm_le q p
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

private theorem near_minimum {V : Configuration N} {p q : AffineMode}
    (hp : empirical V p = ell V) (he : ell V ≤ t) (ht : t ≤ 1) (hq : q ∈ ball p (t/2)) :
    empirical V q ≤ 3*t := by
  rw [mem_ball,dist_eq_norm] at hq
  refine (local_bound V p q).trans ?_
  nlinarith [norm_nonneg (q-p)]

instance finite_directions : IsFiniteMeasure directions := by
  refine isFiniteMeasure_restrict.mpr (ne_of_lt ?_)
  have h : annulus ⊆ closedBall (0 : AffineMode) 2 := by
    intro q hq
    simpa [Metric.mem_closedBall] using hq.2
  exact lt_of_le_of_lt (measure_mono h) measure_closedBall_lt_top

def coefficient (b : ℝ) :=
  modes.real (ball 0 1) / 2 ^ 4 * (3:ℝ) ^ (-(b+4))

theorem coefficient_pos (b : ℝ) : 0 < coefficient b := by
  have hp : 0 < modes.real (ball 0 1) := ENNReal.toReal_pos
    (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold coefficient
  positivity

private theorem scaling (p : AffineMode) (ht : 0 < t) :
    modes.real (ball p (t/2)) * (3*t) ^ (-(b+4)) = coefficient b * t ^ (-b) := by
  have hdim : Module.finrank ℝ AffineMode = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ (Velocity × ℝ)).finrank_eq,Module.finrank_prod]
    simp [Velocity]
  rw [measureReal_def,Measure.addHaar_ball_of_pos _ _ (half_pos ht),hdim,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),coefficient,
    mul_rpow (by norm_num) ht.le,div_pow]
  have he : t ^ (4:ℕ) * t ^ (-(b+4)) = t ^ (-b) := by
    rw [← rpow_natCast,← rpow_add ht]
    norm_num
  rw [← he,measureReal_def]
  ring

private theorem from_annulus (hb : 0 < b) (V : Configuration N)
    (ha : ∀ᵐ q ∂directions, 0 < empirical V q)
    (hi : Integrable (fun q => empirical V q ^ (-(b+4))) directions)
    (ht : 0 < t) (ht' : t ≤ 1) (he : ell V ≤ t) :
    coefficient b * t ^ (-b) ≤ ∫ q, empirical V q ^ (-(b+4)) ∂directions := by
  obtain ⟨p,hp,hm⟩ := ell_attained V
  have hs := ball_subset hp ht'
  have hl : modes.restrict (ball p (t/2)) ≤ directions := Measure.restrict_mono hs le_rfl
  have hx : IntegrableOn (fun q => empirical V q ^ (-(b+4))) annulus modes := hi
  have hn : 0 ≤ᶠ[ae directions] (fun q => empirical V q ^ (-(b+4))) :=
    ae_of_all _ fun q => Real.rpow_nonneg (empirical_nonneg V q) _
  rw [← scaling p ht,← smul_eq_mul,← setIntegral_const]
  refine le_trans ?_ (setIntegral_mono_set hx hn (Filter.Eventually.of_forall hs))
  refine integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) (hi.mono_measure hl) ?_
  filter_upwards [ae_mono hl ha,ae_restrict_mem measurableSet_ball] with q hq hq'
  exact Real.rpow_le_rpow_of_nonpos hq (near_minimum hm he ht' hq') (by linarith)

theorem recover (hb : 0 < b) (V : Configuration N)
    (ha : ∀ᵐ q ∂directions, 0 < empirical V q)
    (hi : Integrable (fun q => empirical V q ^ (-(b+4))) directions) :
    0 < ell V ∧ ell V ^ (-b) ≤ 1 + (coefficient b)⁻¹ *
      ∫ q, empirical V q ^ (-(b+4)) ∂directions := by
  let Y := (coefficient b)⁻¹ * ∫ q, empirical V q ^ (-(b+4)) ∂directions
  have hY : 0 ≤ Y := mul_nonneg (inv_nonneg.mpr (coefficient_pos b).le)
    (integral_nonneg fun q => Real.rpow_nonneg (empirical_nonneg V q) _)
  have hc (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (he : ell V ≤ t) : t ^ (-b) ≤ Y :=
    (le_inv_mul_iff₀ (coefficient_pos b)).mpr (from_annulus hb V ha hi ht ht' he)
  have hp : 0 < ell V := by
    by_contra! h
    have h₁ : 1 ≤ 1 + Y := le_add_of_nonneg_right hY
    have h₂ : 0 < (1 + Y) ^ (-b⁻¹) := by positivity
    have h₃ := hc _ h₂ (rpow_le_one_of_one_le_of_nonpos h₁ (by simp [hb.le])) (h.trans h₂.le)
    rw [← rpow_mul (by positivity),neg_mul_neg,inv_mul_cancel₀ hb.ne',rpow_one] at h₃
    linarith
  refine ⟨hp,?_⟩
  rcases le_total (ell V) 1 with h | h
  · exact (hc _ hp h le_rfl).trans (le_add_of_nonneg_left zero_le_one)
  exact (rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hb.le)).trans
    (le_add_of_nonneg_right hY)

end FengWangKac.Sharp.Geometry
