import FengWangKac.GaussianPoincareMoment
import FengWangKac.FluxTruncation

/-!
# A family with a fixed Maxwellian radial distribution

The angular perturbation changes sign when two coordinates are swapped
and is invariant under reflection through the origin. Thus it preserves
every radial moment and the momentum. On an open part of an arbitrarily
distant shell the ratio to the Maxwellian can be made arbitrarily small.
-/

noncomputable section
open MeasureTheory Real Set
open scoped InnerProductSpace ContDiff

namespace FengWangKac.ReferenceFloor

def swap : Velocity ≃ₗᵢ[ℝ] Velocity :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) 1)

def angle (v : Velocity) := v 0 ^ 2 - v 1 ^ 2

def perturb (R : ℝ) (v : Velocity) :=
  fluxCutoff R v * (smoothTransition (angle v) - smoothTransition (-angle v))

def plateau (R : ℝ) (v : Velocity) :=
  smoothTransition (angle v - 1) * smoothTransition (R - bracket v)

def density (R ε : ℝ) (v : Velocity) :=
  maxwellian v * (1 - (1 - ε) * perturb R v)

/-- A single envelope parameter for every radius and every depth. -/
def envelope := 2 + 2 * maxwellianScale⁻¹

theorem envelope_pos : 0 < envelope := by
  have := maxwellianScale_pos
  unfold envelope
  positivity

theorem swap_angle (v : Velocity) : angle (swap v) = -angle v := by
  have h₀ : swap v 0 = v 1 := by
    change v ((Equiv.swap (0 : Fin 3) 1).symm 0) = v 1
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  have h₁ : swap v 1 = v 0 := by
    change v ((Equiv.swap (0 : Fin 3) 1).symm 1) = v 0
    rw [Equiv.symm_swap, Equiv.swap_apply_right]
  simp [angle, h₀, h₁]

theorem swap_perturb (R : ℝ) (v : Velocity) :
    perturb R (swap v) = -perturb R v := by
  simp only [perturb, fluxCutoff, bracket, LinearIsometryEquiv.norm_map,
    swap_angle, neg_neg]
  ring

theorem density_neg (R ε : ℝ) (v : Velocity) :
    density R ε (-v) = density R ε v := by
  simp [density, maxwellian, perturb, fluxCutoff, bracket, angle]

theorem angle_smooth : ContDiff ℝ ∞ angle :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)

theorem perturb_smooth (R : ℝ) : ContDiff ℝ ∞ (perturb R) :=
  (fluxCutoff_smooth R).mul ((smoothTransition.contDiff.comp angle_smooth).sub
    (smoothTransition.contDiff.comp angle_smooth.neg))

theorem plateau_continuous (R : ℝ) : Continuous (plateau R) :=
  ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous.comp
    (angle_smooth.continuous.sub continuous_const)).mul
    ((show ContDiff ℝ ∞ smoothTransition from smoothTransition.contDiff).continuous.comp (continuous_const.sub (show Continuous bracket by unfold bracket; fun_prop)))

theorem density_smooth (R ε : ℝ) : ContDiff ℝ ∞ (density R ε) := by
  have h : ContDiff ℝ ∞ maxwellian :=
    contDiff_const.mul (contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)).exp
  exact h.mul (contDiff_const.sub (contDiff_const.mul (perturb_smooth R)))

theorem perturb_bound (R : ℝ) (v : Velocity) : |perturb R v| ≤ 1 := by
  rw [perturb, abs_mul, abs_of_nonneg (fluxCutoff_nonneg _ _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (fluxCutoff_le_one _ _)).trans ?_
  apply abs_le.mpr
  constructor
  · linarith [smoothTransition.nonneg (angle v),smoothTransition.le_one (-angle v)]
  · linarith [smoothTransition.le_one (angle v),smoothTransition.nonneg (-angle v)]

theorem plateau_bound (R : ℝ) (v : Velocity) : plateau R v ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
   (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
     (smoothTransition.le_one _)⟩

theorem density_plateau (R ε : ℝ) (v : Velocity) (hv : plateau R v ≠ 0) :
    density R ε v = maxwellian v * ε := by
  have h₁ : 1 ≤ angle v := by
    by_contra! h
    exact hv (by rw [plateau,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),zero_mul])
  have h₂ : bracket v ≤ R := by
    by_contra! h
    exact hv (by rw [plateau,smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le),mul_zero])
  rw [density, perturb, fluxCutoff_one h₂, smoothTransition.one_of_one_le h₁,
    smoothTransition.zero_of_nonpos (by linarith : -angle v ≤ 0)]
  ring

theorem plateau_axis {r : ℝ} (hr : 2 ≤ r) :
    plateau (r + 3) (EuclideanSpace.single 0 r) = 1 := by
  have h₁ : 1 ≤ angle (EuclideanSpace.single 0 r) - 1 := by
    norm_num [angle, EuclideanSpace.single_apply]
    nlinarith
  have h₂ : 1 ≤ r + 3 - bracket (EuclideanSpace.single 0 r) := by
    have hb := bracket_sq (EuclideanSpace.single 0 r)
    simp only [EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs] at hb
    nlinarith [bracket_pos (EuclideanSpace.single 0 r)]
  rw [plateau,smoothTransition.one_of_one_le h₁,smoothTransition.one_of_one_le h₂,one_mul]

variable {R ε : ℝ}

theorem density_bounds (R : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (v : Velocity) :
    maxwellian v * ε ≤ density R ε v ∧ density R ε v ≤ 2 * maxwellian v := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (perturb_bound R v)
  rw [density, mul_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left (by nlinarith) (maxwellian_pos v).le,
    mul_le_mul_of_nonneg_left (by nlinarith) (maxwellian_pos v).le⟩

theorem density_pos (R : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (v : Velocity) :
    0 < density R ε v :=
  (mul_pos (maxwellian_pos v) hε).trans_le (density_bounds R hε hε' v).1

theorem density_gaussian (R : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (v : Velocity) :
    density R ε v ≤ envelope * exp (-‖v‖ ^ 2 / envelope) := by
  have h : 2 ≤ envelope := by
    unfold envelope
    linarith [inv_pos.mpr maxwellianScale_pos]
  refine (density_bounds R hε hε' v).2.trans ?_
  rw [maxwellian, ← mul_assoc]
  apply mul_le_mul _ _ (exp_pos _).le envelope_pos.le
  · unfold envelope
    linarith
  · apply exp_le_exp.mpr
    rw [le_div_iff₀ envelope_pos]
    nlinarith [mul_nonneg (sq_nonneg ‖v‖) (sub_nonneg.mpr h)]

theorem integral_swap (g : Velocity → ℝ) : (∫ v, g (swap v)) = ∫ v, g v :=
  swap.measurePreserving.integral_comp swap.toHomeomorph.measurableEmbedding g

/-- Every integrable radial observable has exactly its Maxwellian expectation. -/
theorem radial (R ε : ℝ) {g : Velocity → ℝ} (hg : ∀ v, g (swap v) = g v)
    (hi : Integrable (fun v => g v * maxwellian v)) :
    (∫ v, g v * density R ε v) = ∫ v, g v * maxwellian v := by
  let k (v : Velocity) := perturb R v * (g v * maxwellian v)
  have hk : Integrable k :=
    hi.bdd_mul (perturb_smooth R).continuous.aestronglyMeasurable
      ⟨1,fun v => by simpa using perturb_bound R v⟩
  have he : (fun v => k (swap v)) = fun v => - k v := by
    funext v
    simp only [k, hg, swap_perturb, maxwellian, LinearIsometryEquiv.norm_map, neg_mul]
  have hz := integral_swap k
  rw [he, integral_neg] at hz
  have hz' : (∫ v, k v) = 0 := by linarith
  have hfun : (fun v => g v * density R ε v) =
      fun v => g v * maxwellian v - (1 - ε) * k v := by
    funext v
    unfold k density
    ring
  rw [hfun,integral_sub hi (hk.const_mul _),integral_const_mul,hz',mul_zero,sub_zero]

theorem density_mass (R ε : ℝ) : (∫ v, density R ε v) = 1 := by
  simpa only [one_mul,integral_maxwellian] using radial R ε (g := fun _ => 1) (fun _ => rfl)
    (by simpa only [one_mul] using integrable_maxwellian)

theorem density_energy (R ε : ℝ) : (∫ v, ‖v‖ ^ 2 * density R ε v) = 3 := by
  rw [radial R ε (g := fun v => ‖v‖ ^ 2) (by simp) integrable_norm_sq_maxwellian]
  let e := fun i : Fin 3 => (EuclideanSpace.single i 1 : Velocity)
  have he (v : Velocity) : ‖v‖ ^ 2 * maxwellian v =
      ∑ i, ⟪e i,v⟫_ℝ ^ 2 * maxwellian v := by
    simp [e, EuclideanSpace.inner_single_left, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  simp_rw [he]
  rw [integral_finset_sum _ fun i _ => integrable_inner_sq_maxwellian (e i)]
  simp [e,integral_inner_sq_maxwellian]

theorem density_momentum (R ε : ℝ) : (∫ v, density R ε v • v) = 0 := by
  have h := integral_neg_eq_self (fun v => density R ε v • v) volume
  simp only [density_neg, smul_neg, integral_neg] at h
  have hz := neg_eq_iff_add_eq_zero.mp h
  rw [← two_smul ℝ] at hz
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end FengWangKac.ReferenceFloor
