import FengWangKac.LocalLandau
import FengWangKac.ContinuumBasic

/-!
# Centering the relative score with local-in-time derivative bounds

The constants in the spatial integrability estimates depend on the
observation time. The vanishing translation and dilation moments use
only conservation and integration by parts at this fixed time.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Finset Metric
open scoped InnerProductSpace

namespace FengWangKac.LocalLandauInputs

variable {a : InitialBounds} {u : ℝ → Velocity → ℝ} {t : ℝ}

theorem dissipation_integrable (h : LocalLandauInputs a u) (ht : 0 < t) :
    Integrable (landauDissipationDensity (u t)) := (h.entropy_identity t ht).1

theorem continuum_data (h : LocalLandauInputs a u) (ht : 0 < t) :
    ∃ D : ℝ, Continuum.Data (u t) (maxwellianScore (u t)) D := by
  obtain ⟨l,hl,L,hL,G,_,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  have hG := hf.gradient_nonneg
  refine ⟨G+1, ?_⟩
  have he : maxwellianScore (u t) = fun v => logGradient (u t) v + v :=
    funext fun v => logGradient_maxwellian_ratio hd (h.pos t ht.le) v
  rw [he]
  refine ⟨hd.continuous,h.pos t ht.le,hf.diff.continuous.add continuous_id,by positivity,?_,?_⟩
  · intro v
    rw [add_mul,one_mul]
    exact (norm_add_le _ _).trans (add_le_add (hf.gradient _) (norm_le_bracket _))
  · have hw := hp.fluxWeight hl hL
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

private theorem score_component {f : Velocity → ℝ} (hd : Differentiable ℝ f)
    (hp : ∀ v, 0 < f v) (v : Velocity) (k : Fin 3) :
    fderiv ℝ f v (EuclideanSpace.single k 1) = (f v • logGradient f v) k := by
  have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient f v)
  rw [← gradient_eq_density_smul_logGradient hd hp]
  simpa only [gradient,toDual_symm_apply,star_trivial,one_mul] using hi

private theorem derivative_component (v : Velocity) (k : Fin 3) :
    fderiv ℝ (fun w : Velocity => w k) v (EuclideanSpace.single k 1) = 1 := by
  have he : fderiv ℝ (fun w : Velocity => w k) v = EuclideanSpace.proj (𝕜 := ℝ) k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.fderiv
  rw [he]
  simp


private theorem score_ibp (h : LocalLandauInputs a u) (ht : 0 < t)
    (k : Fin 3) (g : Velocity → ℝ) (hg : Differentiable ℝ g) (hb : ∀ v, ‖g v‖ ≤ bracket v)
    (d : ℝ) (he : ∀ v, fderiv ℝ g v (EuclideanSpace.single k 1) = d) :
    Integrable (fun v => g v * (u t v • logGradient (u t) v) k) ∧
      (∫ v, g v * (u t v • logGradient (u t) v) k) = -d := by
  obtain ⟨_,H⟩ := h.continuum_data ht
  have hi := Integrable.of_integral_ne_zero ((h.mass t ht.le).trans_ne one_ne_zero)
  obtain ⟨_,_,_,_,G,_,hB⟩ := h.nearby t ht
  have hf := (hB t (mem_ball_self ht)).2.1
  have hd := (h.space t ht).differentiable (by norm_num)
  have hgf : Integrable (fun v => g v * u t v) := by
    apply H.integrable_mul (by decide : 1 ≤ 4) hg.continuous (M := 1)
    simpa only [pow_one,one_mul] using hb
  have ha : Integrable (fun v => g v * (u t v • logGradient (u t) v) k) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp hf.diff.continuous
    have hx : Integrable (fun v => (g v * logGradient (u t) v k) * u t v) := by
      refine H.integrable_mul (by decide : 2 ≤ 4) (hg.continuous.mul hc) (M := G) ?_
      intro v
      have hv := bracket_pos v
      rw [norm_mul]
      exact (mul_le_mul (hb v) ((PiLp.norm_apply_le _ _).trans (hf.gradient v))
        (norm_nonneg _) hv.le).trans_eq (by ring)
    refine hx.congr (ae_of_all _ fun v => ?_)
    simp only [PiLp.smul_apply,smul_eq_mul]
    ring
  have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := g) (g := u t) (v := EuclideanSpace.single k 1) (μ := volume)
    (by simp_rw [he]; exact hi.const_mul d)
    (by simp_rw [score_component hd (h.pos t ht.le)]; exact ha) hgf hg hd
  refine ⟨ha,?_⟩
  simpa only [he,score_component hd (h.pos t ht.le),integral_const_mul,h.mass t ht.le,mul_one]
    using heq

private theorem mean_score_zero (h : LocalLandauInputs a u) (ht : 0 < t) :
    (∫ v, u t v • maxwellianScore (u t) v) = 0 := by
  obtain ⟨_,H⟩ := h.continuum_data ht
  have heq : (fun v => u t v • maxwellianScore (u t) v) =
      fun v => u t v • logGradient (u t) v + u t v • v := by
    funext v
    rw [maxwellianScore,logGradient_maxwellian_ratio
      ((h.space t ht).differentiable (by norm_num)) (h.pos t ht.le),smul_add]
  have hv := h.momentum_int t ht.le
  have hi : Integrable (fun v => u t v • logGradient (u t) v) := by
    refine (H.score_int.sub hv).congr ?_
    rw [heq]
    filter_upwards with v
    exact add_sub_cancel_right _ _
  rw [heq,integral_add hi hv,h.momentum t ht.le,add_zero]
  ext k
  have he := (h.score_ibp ht k (fun _ => 1) (differentiable_const _)
    (by simpa using bracket_ge_one) 0 (by simp)).2
  have hid := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k).integral_comp_comm hi
  simpa using hid.symm.trans
    (by simpa using he : (∫ v, (u t v • logGradient (u t) v) k) = 0)

private theorem trace_score_zero (h : LocalLandauInputs a u) (ht : 0 < t) :
    (∫ v, ⟪v,maxwellianScore (u t) v⟫_ℝ * u t v) = 0 := by
  have he (k : Fin 3) := h.score_ibp ht k (fun v => v k)
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable
    (fun v => (PiLp.norm_apply_le v k).trans (norm_le_bracket v)) 1
    (fun v => derivative_component v k)
  have heq (v : Velocity) : ⟪v,maxwellianScore (u t) v⟫_ℝ * u t v =
      (∑ k : Fin 3, v k * (u t v • logGradient (u t) v) k) + ‖v‖ ^ 2 * u t v := by
    rw [maxwellianScore,logGradient_maxwellian_ratio
      ((h.space t ht).differentiable (by norm_num)) (h.pos t ht.le),inner_add_right,
      real_inner_self_eq_norm_sq,add_mul,mul_comm ⟪_,_⟫_ℝ,← real_inner_smul_right,
      real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
    rfl
  simp_rw [heq]
  rw [integral_add (integrable_finset_sum _ fun k _ => (he k).1) (h.energy_int t ht.le),
    integral_finset_sum _ (fun k _ => (he k).1),h.energy t ht.le]
  simp only [fun k => (he k).2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- Translation and dilation centering at every positive time. -/
theorem continuum_centered (h : LocalLandauInputs a u) (ht : 0 < t) :
    Continuum.Centered (u t) (maxwellianScore (u t)) :=
  ⟨h.momentum t ht.le,h.mean_score_zero ht,h.trace_score_zero ht⟩

end FengWangKac.LocalLandauInputs
