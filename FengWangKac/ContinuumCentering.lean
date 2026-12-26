import FengWangKac.ContinuumBasic

/-!
# Orthogonality of the Maxwellian relative score

Testing a spatial derivative against one gives the translation condition.
Testing against the corresponding coordinate and summing gives the trace
condition. The additional terms in the relative score are the conserved
momentum and energy.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ} {t : ℝ}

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

namespace ClassicalInputs

private theorem score_ibp (h : ClassicalInputs a b u) (ht : 0 < t)
    (k : Fin 3) (g : Velocity → ℝ) (hg : Differentiable ℝ g) (hb : ∀ v, ‖g v‖ ≤ bracket v)
    (d : ℝ) (he : ∀ v, fderiv ℝ g v (EuclideanSpace.single k 1) = d) :
    Integrable (fun v => g v * (u t v • logGradient (u t) v) k) ∧
      (∫ v, g v * (u t v • logGradient (u t) v) k) = -d := by
  have H := h.continuum_data ht
  have hi := Integrable.of_integral_ne_zero ((h.mass t ht.le).trans_ne one_ne_zero)
  have hf := h.flux t ht
  have hd := (h.space t ht).differentiable (by norm_num)
  have hgf : Integrable (fun v => g v * u t v) := by
    apply H.integrable_mul (by decide : 1 ≤ 4) hg.continuous (M := 1)
    simpa only [pow_one,one_mul] using hb
  have ha : Integrable (fun v => g v * (u t v • logGradient (u t) v) k) := by
    have hc := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k).comp hf.diff.continuous
    have hx : Integrable (fun v => (g v * logGradient (u t) v k) * u t v) := by
      refine H.integrable_mul (by decide : 2 ≤ 4) (hg.continuous.mul hc) (M := b.G) ?_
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

private theorem mean_score_zero (h : ClassicalInputs a b u) (ht : 0 < t) :
    (∫ v, u t v • maxwellianScore (u t) v) = 0 := by
  have H := h.continuum_data ht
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

private theorem trace_score_zero (h : ClassicalInputs a b u) (ht : 0 < t) :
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
theorem continuum_centered (h : ClassicalInputs a b u) (ht : 0 < t) :
    Continuum.Centered (u t) (maxwellianScore (u t)) :=
  ⟨h.momentum t ht.le,h.mean_score_zero ht,h.trace_score_zero ht⟩

end ClassicalInputs
end FengWangKac
