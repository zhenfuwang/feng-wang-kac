import FengWangKac.Macroscopic

/-!
# The quadratic form of an affine observable

For x = (e,b), the moment functional below tests the weighted square
of the affine function v ↦ ⟪v,e⟫ − b. It is linear in the thirteen moments,
so empirical averaging and integration both commute with it.
-/

noncomputable section
open MeasureTheory Finset
open scoped InnerProductSpace

namespace FengWangKac

/-- Weighted mass, momentum and second moment of a single velocity. -/
def macroVector (v : Velocity) : MacroMoments := fun a => macroObservable a v

def macroLinear (z : MacroMoments) (u : Velocity) : ℝ :=
  ∑ i, macroMomentum z i * u i

def macroQuadratic (z : MacroMoments) (u : Velocity) : ℝ :=
  ∑ i, ∑ j, macroSecond z i j * u i * u j

/-- Testing the moments against the square of an affine function. -/
def macroForm (x : Velocity × ℝ) : MacroMoments →L[ℝ] ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, (x.1 i * x.1 j) •
    ContinuousLinearMap.proj (.inr (.inr (i,j)))) -
  (2 * x.2) • (∑ i : Fin 3, x.1 i • ContinuousLinearMap.proj (.inr (.inl i))) +
  x.2 ^ 2 • ContinuousLinearMap.proj (.inl ())

theorem macroForm_apply (x : Velocity × ℝ) (z : MacroMoments) :
    macroForm x z = macroQuadratic z x.1 - 2 * x.2 * macroLinear z x.1 +
      x.2 ^ 2 * macroMass z := by
  simp only [macroForm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, macroQuadratic, macroLinear, macroMass, macroMomentum, macroSecond]
  congr 2
  · apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  · congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _

theorem continuous_macroForm :
    Continuous (fun a : MacroMoments × (Velocity × ℝ) => macroForm a.2 a.1) := by
  simp only [macroForm_apply, macroQuadratic, macroLinear, macroSecond, macroMomentum, macroMass]
  fun_prop

theorem macroForm_smul (x : Velocity × ℝ) (a : ℝ) (z : MacroMoments) :
    macroForm (a • x) z = a ^ 2 * macroForm x z := by
  have hl : macroLinear z (a • x.1) = a * macroLinear z x.1 := by
    simp only [macroLinear, PiLp.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hq : macroQuadratic z (a • x.1) = a ^ 2 * macroQuadratic z x.1 := by
    simp only [macroQuadratic, PiLp.smul_apply, smul_eq_mul, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [macroForm_apply, macroForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hl, hq]
  ring

theorem macroLinear_vector (v u : Velocity) :
    macroLinear (macroVector v) u = weight v * ⟪v, u⟫_ℝ := by
  simp only [macroLinear, macroMomentum, macroVector, macroObservable, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem macroForm_vector (x : Velocity × ℝ) (v : Velocity) :
    macroForm x (macroVector v) = weight v * (⟪v, x.1⟫_ℝ - x.2) ^ 2 := by
  have hq : macroQuadratic (macroVector v) x.1 = weight v * ⟪v, x.1⟫_ℝ ^ 2 := by
    simp only [macroQuadratic, macroSecond, macroVector, macroObservable, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, sq, sum_mul, mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [macroForm_apply, macroLinear_vector, hq]
  change _ + x.2 ^ 2 * weight v = _
  ring

theorem macroEmpirical_eq {N : ℕ} (V : Configuration N) :
    macroEmpirical V = (N : ℝ)⁻¹ • ∑ i, macroVector (V i) := by
  funext a
  simp only [macroEmpirical, Pi.smul_apply, sum_apply, smul_eq_mul, macroVector, div_eq_inv_mul]

theorem macroForm_empirical {N : ℕ} (V : Configuration N) (x : Velocity × ℝ) :
    macroForm x (macroEmpirical V) =
      (∑ i, weight (V i) * (⟪V i, x.1⟫_ℝ - x.2) ^ 2) / N := by
  simp only [macroEmpirical_eq, map_smul, map_sum, macroForm_vector, smul_eq_mul, div_eq_inv_mul]

theorem integrable_macroVector {f : Velocity → ℝ} (hf : Integrable f) :
    Integrable (fun v => f v • macroVector v) := by
  have hv : Continuous macroVector := continuous_pi continuous_macroObservable
  refine hf.mono (hf.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_smul]
  refine mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_)
  intro a
  rw [Real.norm_eq_abs]
  exact abs_macroObservable_le a v

theorem macroMean_eq {f : Velocity → ℝ} (hf : Integrable f) :
    macroMean f = ∫ v, f v • macroVector v := by
  funext a
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : MacroIndex => ℝ) a).integral_comp_comm
    (integrable_macroVector hf)
  simpa only [macroMean, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
    macroVector, mul_comm] using h

theorem macroForm_mean {f : Velocity → ℝ} (hf : Integrable f) (x : Velocity × ℝ) :
    Integrable (fun v => f v * (weight v * (⟪v, x.1⟫_ℝ - x.2) ^ 2)) ∧
    macroForm x (macroMean f) = ∫ v, f v * (weight v * (⟪v, x.1⟫_ℝ - x.2) ^ 2) := by
  rw [macroMean_eq hf, ← (macroForm x).integral_comp_comm (integrable_macroVector hf)]
  simpa only [map_smul, smul_eq_mul, macroForm_vector] using
    And.intro ((macroForm x).integrable_comp (integrable_macroVector hf))
      (rfl : (∫ v, macroForm x (f v • macroVector v)) = _)

end FengWangKac
