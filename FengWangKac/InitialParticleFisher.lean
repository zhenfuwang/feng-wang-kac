import FengWangKac.ParticleFisherSpace

/-!
# Initial Fisher information of the tensor law

In each coordinate, the initial particle score is the corresponding
one-particle logarithmic gradient. Testing the weak derivative in the
weighted Hilbert space yields the square root of the original Fisher
information, independently of the particle count.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace Finset
open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ} {a : InitialBounds} {f : Velocity → ℝ}

/-- Integrate a single-coordinate observable against a unit-mass tensor. -/
theorem tensorDensity_coordinate {g : Velocity → ℝ} (hf : Integrable f)
    (hm : (∫ v, f v) = 1) (hg : Integrable (fun v => g v * f v)) (i : Fin N) :
    Integrable (fun V => g (V i) * tensorDensity f V) ∧
      (∫ V, g (V i) * tensorDensity f V) = ∫ v, g v * f v := by
  let p (j : Fin N) (v : Velocity) := if j = i then g v * f v else f v
  have hp (j : Fin N) : Integrable (p j) := by
    by_cases hj : j = i
    · simpa [p,hj] using hg
    · simpa [p,hj] using hf
  have he (V : Configuration N) : g (V i) * tensorDensity f V = ∏ j, p j (V j) := by
    rw [tensorDensity, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase univ (fun j => p j (V j)) (mem_univ i), ← mul_assoc]
    refine congrArg₂ (· * ·) (by simp [p]) (prod_congr rfl fun j hj => ?_)
    simp [p,(mem_erase.mp hj).1]
  simp_rw [he]
  refine ⟨Integrable.fintype_prod (μ := fun _ : Fin N => volume) hp, ?_⟩
  rw [integral_fintype_prod_volume_eq_prod (E := fun _ : Fin N => Velocity) p,
    ← mul_prod_erase univ _ (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, ∫ v, p j v) = 1 := by
    apply prod_eq_one
    intro j hj
    simpa [p,(mem_erase.mp hj).1] using hm
  simp [h,p]

/-- For a compact C¹ test, the particle divergence integrates to zero. -/
theorem integral_particleDivergence_one {X : Configuration N → Velocity}
    (hx : ContDiff ℝ 1 X) (hk : HasCompactSupport X) (i : Fin N) :
    (∫ V, particleDivergence X i V) = 0 := by
  have h (k : Fin 3) :
      Integrable (fun V => particleGradient (fun W => X W k) i V k) ∧
      (∫ V, particleGradient (fun W => X W k) i V k) = 0 := by
    let g := fun V => X V k
    let p := injectionAt i (EuclideanSpace.single k 1)
    have hc : ContDiff ℝ 1 g := (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hx
    have hs : HasCompactSupport g :=
      hk.comp_left (g := EuclideanSpace.proj (𝕜 := ℝ) k) (map_zero _)
    have hi : Integrable (fun V => fderiv ℝ g V p) :=
      ((hc.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hs.fderiv_apply ℝ p)
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := g) (v := p)
      (by simp) (by simpa using hi)
      (by simpa using hc.continuous.integrable_of_hasCompactSupport hs)
      (differentiable_const _) (hc.differentiable le_rfl)
    simp_rw [show ∀ V, particleGradient (fun W => X W k) i V k = fderiv ℝ g V p from
      fun V => particleGradient_apply (hc.differentiable le_rfl V) i k]
    exact ⟨hi, by simpa using he⟩
  unfold particleDivergence
  rw [integral_finset_sum _ (fun k _ => (h k).1)]
  exact sum_eq_zero fun k _ => (h k).2

namespace InitialDensity

open ParticleFisher

theorem contDiff_one (h : InitialDensity a f) : ContDiff ℝ 1 f := by
  have hc : ContDiff ℝ 1 (logDensity f) := by
    refine contDiff_one_iff_fderiv.mpr ⟨h.log_diff, ?_⟩
    simpa only [Function.comp_def,logGradient,gradient,LinearIsometryEquiv.apply_symm_apply]
      using (toDual ℝ Velocity).continuous.comp h.gradient_diff.continuous
  simpa only [logDensity,exp_log (h.pos _)] using hc.exp

/-- The square of the L² norm in any particle coordinate equals I₀. -/
theorem productScore_fisher (h : InitialDensity a f) (i : Fin N) :
    Integrable (fun V => ‖productScore f V i‖ ^ 2 * tensorDensity f V) ∧
      (∫ V, ‖productScore f V i‖ ^ 2 * tensorDensity f V) = a.I₀ := by
  obtain ⟨hi,he⟩ := tensorDensity_coordinate (g := fun v => ‖logGradient f v‖ ^ 2)
    h.integrable h.mass h.fisher_int i
  exact ⟨hi,he.trans h.fisher⟩

theorem productScore_memLp (h : InitialDensity a f) (i : Fin N) :
    MemLp (fun V => productScore f V i) 2 (law (tensorDensity f)) := by
  have hc : Continuous (fun V => productScore f V i) :=
    h.gradient_diff.continuous.comp (continuous_apply i)
  have hi := tensorDensity_integrable (N := N) h.integrable
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, law,
    integrable_withDensity_iff_integrable_smul₀' hi.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (h.productScore_fisher i).1.congr ?_
  filter_upwards with V
  rw [ENNReal.toReal_ofReal (tensorDensity_nonneg h.nonneg V), smul_eq_mul, mul_comm]

/-- The explicit tensor score represents every distributional particle derivative. -/
theorem hasWeakScore (h : InitialDensity a f) :
    HasWeakScore (tensorDensity (N := N) f) (productScore f) := by
  have hi := tensorDensity_integrable (N := N) h.integrable
  have hn := ae_of_all volume (tensorDensity_nonneg (N := N) h.nonneg)
  letI := finite_law hi
  refine ⟨fun i => integrable_law hi hn ((h.productScore_memLp i).integrable (by norm_num)), ?_⟩
  intro i X hx hk
  have ht : ContDiff ℝ 1 (tensorDensity (N := N) f) :=
    contDiff_prod (t := univ) (f := fun (j : Fin N) (V : Configuration N) => f (V j))
      fun j _ => h.contDiff_one.comp (contDiff_apply ℝ Velocity j)
  have he := integral_particleDivergence_one (ht.smul hx) hk.smul_left i
  have hf := divergence_int hi (⟨X,hx,hk⟩ : testSpace N) i
  have hg : Integrable (fun V => ⟪productScore f V i, X V⟫_ℝ * tensorDensity f V) := by
    have hc : Continuous (fun V => productScore f V i) :=
      h.gradient_diff.continuous.comp (continuous_apply i)
    have hs : HasCompactSupport (fun V => ⟪productScore f V i, X V⟫_ℝ) := by
      refine HasCompactSupport.of_support_subset_isCompact hk.isCompact ?_
      intro V hv
      exact subset_tsupport X (show X V ≠ 0 from fun hz => hv (by simp [hz]))
    exact hi.bdd_mul (hc.inner hx.continuous).aestronglyMeasurable
      (hs.exists_bound_of_continuous (hc.inner hx.continuous))
  rw [eq_neg_iff_add_eq_zero, ← integral_add hf hg]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with V
  rw [particleDivergence_smul (ht.differentiable le_rfl V) (hx.differentiable le_rfl V),
    particleGradient_tensorDensity (h.contDiff_one.differentiable le_rfl) h.pos,
    real_inner_smul_left, productScore, mul_comm (tensorDensity f V),
    mul_comm (tensorDensity f V)]

/-- The distributional Fisher bound holds with the exact initial norm,
uniformly over all particle counts. -/
theorem particleFisherBound (h : InitialDensity a f) :
    ParticleFisherBound (tensorDensity (N := N) f) (√a.I₀) := by
  intro i X hx hk
  have hi := tensorDensity_integrable (N := N) h.integrable
  have hn := ae_of_all volume (tensorDensity_nonneg (N := N) h.nonneg)
  letI := finite_law hi
  let μ := law (tensorDensity (N := N) f)
  let Y := (h.productScore_memLp i).toLp (fun V => productScore f V i)
  let T : testSpace N := ⟨X,hx,hk⟩
  have hy : (fun V => Y V) =ᵐ[μ] (fun V => productScore f V i) :=
    (h.productScore_memLp i).coeFn_toLp
  have hs : ‖Y‖ = √a.I₀ := by
    have he : ‖Y‖ ^ 2 = a.I₀ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← (h.productScore_fisher i).2,
        ← integral_law hi hn]
      apply integral_congr_ae
      filter_upwards [hy] with V hv
      rw [hv,real_inner_self_eq_norm_sq]
    rw [← he, sqrt_sq (norm_nonneg _)]
  have hp : ⟪Y,toHilbert μ T⟫_ℝ = ∫ V, ⟪productScore f V i, X V⟫_ℝ * tensorDensity f V := by
    rw [toHilbert_pair, ← integral_law hi hn]
    apply integral_congr_ae
    filter_upwards [hy] with V hv
    rw [hv]
  rw [h.hasWeakScore.weak i X hx hk, abs_neg, ← hp, ← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans_eq ?_
  rw [hs, toHilbert_norm, integral_law hi hn]

theorem finiteParticleFisher (h : InitialDensity a f) :
    FiniteParticleFisher (tensorDensity (N := N) f) :=
  ⟨√a.I₀, Real.sqrt_nonneg _, h.particleFisherBound⟩

end InitialDensity
end FengWangKac
