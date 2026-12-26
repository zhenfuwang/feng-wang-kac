import FengWangKac.FisherVariation

/-!
# The Fisher variation as a two-particle observable

Averaging the directed defect in its second variable commutes with
the divergence. The trace of the derivative is a continuous linear
functional, so the singular derivative estimate for the mean flux
also gives the needed interchange of trace and integral.
-/

noncomputable section
open MeasureTheory Real InnerProductSpace
open scoped InnerProductSpace

namespace FengWangKac

def fisherMultiplier (f : Velocity → ℝ) (v : Velocity) :=
  -2 * velocityDivergence (logGradient f) v - ‖logGradient f v‖ ^ 2

def fisherPair (f : Velocity → ℝ) (p : Velocity × Velocity) :=
  (fisherMultiplier f p.1 + fisherMultiplier f p.2) *
    pairDefect f p.1 p.2 * f p.1 * f p.2

namespace FisherPair

variable {f : Velocity → ℝ} {G H K a : ℝ}

def trace : (Velocity →L[ℝ] Velocity) →L[ℝ] ℝ where
  toFun D := ∑ i, D (EuclideanSpace.single i 1) i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]
  cont := continuous_finset_sum _ fun i _ =>
    (PiLp.continuous_apply 2 _ i).comp (continuous_id.clm_apply continuous_const)

theorem divergence_trace {X : Velocity → Velocity} {v : Velocity}
    (h : DifferentiableAt ℝ X v) :
    velocityDivergence X v = trace (fderiv ℝ X v) := by
  change (∑ k : Fin 3, gradient (fun w => X w k) v k) = ∑ k : Fin 3, fderiv ℝ X v (EuclideanSpace.single k 1) k
  refine Finset.sum_congr rfl ?_
  intro k _
  let P := EuclideanSpace.proj (𝕜 := ℝ) k
  have he : fderiv ℝ (fun w => X w k) v = P.comp (fderiv ℝ X v) :=
    (P.hasFDerivAt.comp v h.hasFDerivAt).fderiv
  have hi := EuclideanSpace.inner_single_right k (1 : ℝ) (gradient (fun w => X w k) v)
  rw [gradient, he] at hi ⊢
  simpa only [toDual_symm_apply, ContinuousLinearMap.comp_apply, star_trivial,
    one_mul, P] using hi.symm

theorem multiplier_bound (h : FluxBounds f G H) (v : Velocity) :
    ‖fisherMultiplier f v‖ ≤ (6 * H + G ^ 2) * bracket v ^ 2 := by
  rw [fisherMultiplier, ← FisherVariation.test_self]
  exact FisherVariation.test_bound h h v

theorem multiplier_measurable (h : FluxBounds f G H) : Measurable (fisherMultiplier f) := by
  have hm : Measurable (velocityDivergence (logGradient f)) := by
    rw [show velocityDivergence (logGradient f) = trace ∘ fderiv ℝ (logGradient f)
      from funext fun v => divergence_trace (h.diff v)]
    exact trace.continuous.measurable.comp (measurable_fderiv ℝ _)
  exact (measurable_const.mul hm).sub (h.diff.continuous.norm.measurable.pow_const 2)

theorem off_diagonal : ∀ᵐ p : Velocity × Velocity ∂volume.prod volume, p.1 ≠ p.2 :=
  (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun continuous_fst continuous_snd).measurableSet).mpr
    (ae_of_all _ ae_velocity_ne)

theorem directed_measurable (h : FluxBounds f G H) :
    AEStronglyMeasurable (Function.uncurry (directedDefect f)) (volume.prod volume) := by
  let D := fderiv ℝ (Function.uncurry (collisionFlux f))
  let i := ContinuousLinearMap.inl ℝ Velocity Velocity
  let P := fun L : (Velocity × Velocity) →L[ℝ] Velocity => L.comp i
  have hP : Continuous P := continuous_id.clm_comp continuous_const
  have hm : Measurable (fun z : Velocity × Velocity =>
      ⟪collisionFlux f z.1 z.2, logGradient f z.1⟫_ℝ) :=
    (continuous_fst.inner (𝕜 := ℝ) continuous_snd :
      Continuous (fun z : Velocity × Velocity => ⟪z.1,z.2⟫_ℝ)).measurable.comp
      (h.measurable_collisionFlux_pair.prodMk (h.diff.continuous.measurable.comp measurable_fst))
  refine (((trace.continuous.comp hP).measurable.comp
    (measurable_fderiv ℝ (Function.uncurry (collisionFlux f)))).add hm).aestronglyMeasurable.congr ?_
  filter_upwards [off_diagonal] with ⟨v,w⟩ hw
  have hi : HasFDerivAt (fun x : Velocity => (x,w)) i v :=
    (hasFDerivAt_id v).prodMk (hasFDerivAt_const w v)
  change v ≠ w at hw
  have he := ((h.differentiableAt_pair hw).hasFDerivAt.comp v hi).fderiv
  change fderiv ℝ (fun x => collisionFlux f x w) v = P (D (v,w)) at he
  change trace (P (D (v,w))) + _ = directedDefect f v w
  rw [directedDefect, divergence_trace (h.differentiableAt_flux hw), he]

/-- Integrating out the collision partner gives exactly the mean defect. -/
theorem mean (h : FluxBounds f G H) (hw : FluxWeight f K a) (v : Velocity) :
    Integrable (fun w => directedDefect f v w * f w) ∧
    (∫ w, directedDefect f v w * f w) = meanDefect f v := by
  obtain ⟨hi,hd⟩ := h.weighted_derivative hw v
  have hj := h.weighted_integrable hw v
  let L := innerSL ℝ (logGradient f v)
  have ht := trace.integrable_comp hi
  have hs := L.integrable_comp hj
  have he : (fun w => directedDefect f v w * f w) =ᵐ[volume]
      (fun w => trace (f w • fderiv ℝ (fun x => collisionFlux f x w) v) +
        L (f w • collisionFlux f v w)) := by
    filter_upwards [ae_velocity_ne v] with w hw'
    rw [directedDefect, divergence_trace (h.differentiableAt_flux hw'), map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, add_mul, mul_comm _ (f w),
      mul_comm _ (f w), real_inner_comm]
    rfl
  refine ⟨(ht.add hs).congr he.symm,?_⟩
  rw [integral_congr_ae he, integral_add ht hs, trace.integral_comp_comm hi,
    L.integral_comp_comm hj, meanDefect]
  change _ = velocityDivergence (weightedFlux f f) v + ⟪weightedFlux f f v,logGradient f v⟫_ℝ
  rw [divergence_trace hd.differentiableAt, hd.fderiv, real_inner_comm]
  rfl

end FisherPair
end FengWangKac
