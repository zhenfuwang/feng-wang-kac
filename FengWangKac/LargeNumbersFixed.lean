import FengWangKac.LargeNumbersMoment

/-!
# Conditional partition function with one velocity fixed

The self interaction contributes a deterministic vector. The other N
particles are integrated against the product density, and the energy cap
uses N + 1 throughout. Thus the one-particle case is included.
-/

noncomputable section

open MeasureTheory Real Finset

namespace FengWangKac

/-- Coefficient of the normalized square of the empirical sum. -/
def squareTilt (D : ℝ) := 1 / (192 * D ^ 2)

/-- Dimension three, the correction from the self interaction, and the scalar
square exponential estimate. -/
def fixedPartitionBound (B D : ℝ) := 3 * exp (B ^ 2 / (32 * D ^ 2)) * (1 + 4 * exp 1)

theorem fixedPartitionBound_pos (B D : ℝ) : 0 < fixedPartitionBound B D := by
  unfold fixedPartitionBound
  positivity

private theorem norm_sq_max_coordinate (v : Velocity) :
    ∃ k : Fin 3, ‖v‖ ^ 2 ≤ 3 * (v k) ^ 2 := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun j => (v j) ^ 2) univ_nonempty
  refine ⟨k, ?_⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine (sum_le_sum hk).trans_eq ?_
  simp [nsmul_eq_mul]

private theorem single_coordinate_bound {n D B x d r : ℝ}
    (hn : 1 ≤ n) (hD : 0 < D) (hd : |d| ≤ B) (hr : r ≤ 3 * (x + d) ^ 2) :
      squareTilt D * n * (n⁻¹ ^ 2 * r) ≤
      B ^ 2 / (32 * D ^ 2) + (x / (4 * (D * √n))) ^ 2 / 2 := by
  have hn' : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hd' : d ^ 2 ≤ B ^ 2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have hx : r ≤ 6 * (x ^ 2 + n * B ^ 2) := by
    linarith only [hr, hd', sq_nonneg (x - d), le_mul_of_one_le_left (sq_nonneg B) hn]
  rw [squareTilt, div_pow, mul_pow (4 : ℝ), mul_pow D, sq_sqrt hn'.le]
  field_simp
  linarith only [hx]

variable {a B D K : ℝ} {N : ℕ} {f : Velocity → ℝ} {X : Velocity → Velocity}
    {d : Velocity} {S : Set (Configuration N)}

private theorem coord_sum (V : Configuration N) (k : Fin 3) :
    (∑ j, X (V j)) k = ∑ j, X (V j) k :=
  map_sum (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) k) (fun j => X (V j)) univ

/-- The fixed-velocity estimate in Lemma 5.11 for a vector of centered observables
with local moment generating function bounds. S can depend on the fixed velocity. -/
theorem fixed_velocity_partition (ha : 0 < a) (hD : 0 < D) (hB : 0 ≤ B)
    (hscale : B * K ≤ 4 * a * D ^ 2)
    (hX : Measurable X) (hb : ∀ v, ‖X v‖ ≤ B * bracket v ^ 2)
    (hm : ∀ k, LocalMomentBound volume f (fun v => X v k) a D)
    (hf : ∀ᵐ v ∂volume, 0 ≤ f v) (h1 : (∫ v, f v) = 1)
    (hS : MeasurableSet S) (hcap : ∀ V ∈ S, energy V ≤ K * (N + 1 : ℝ))
    (hd : ‖d‖ ≤ B) :
    let U := S.indicator (fun V => squareTilt D * (N + 1 : ℝ) *
      ‖(N + 1 : ℝ)⁻¹ • ((∑ j, X (V j)) + d)‖ ^ 2)
    Integrable (fun V => exp (U V) * tensorDensity f V) ∧
      (∫ V, exp (U V) * tensorDensity f V) ≤ fixedPartitionBound B D := by
  intro U
  let n : ℝ := N + 1
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn' := zero_lt_one.trans_le hn
  let Y (k : Fin 3) (V : Configuration N) := ∑ j, X (V j) k
  let A (k : Fin 3) := S.indicator (fun V => (Y k V / (4 * (D * √n))) ^ 2 / 2)
  let Z (k : Fin 3) (V : Configuration N) := exp (A k V) * tensorDensity f V
  have hsum : Measurable (fun V : Configuration N => ∑ j, X (V j)) :=
    measurable_fun_sum _ fun i _ => hX.comp (measurable_pi_apply i)
  have hZ (k : Fin 3) : Integrable (Z k) ∧ (∫ V, Z k V) ≤ 1 + 4 * exp 1 := by
    have hY : Measurable (Y k) :=
      measurable_fun_sum _ fun i _ => (PiLp.continuous_apply 2 _ k).measurable.comp
        (hX.comp (measurable_pi_apply i))
    refine ((hm k).sum hf N).square_exponential ha (by positivity)
      (tensorDensity_nonneg_ae hf) (tensorDensity_mass_one h1) hY hS ?_
    intro V hV
    calc
      _ ≤ ∑ j, |X (V j) k| := abs_sum_le_sum_abs _ _
      _ ≤ B * energy V := by
        rw [energy, mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (X (V j)) k).trans (hb _)
      _ ≤ B * (K * n) := mul_le_mul_of_nonneg_left (hcap V hV) hB
      _ ≤ _ := by
        rw [mul_pow, sq_sqrt (by positivity)]
        unfold n
        linarith only [mul_le_mul_of_nonneg_right hscale (by positivity : 0 ≤ (N + 1 : ℝ))]
  let L := exp (B ^ 2 / (32 * D ^ 2))
  have hL : 0 < L := exp_pos _
  have hbound (V : Configuration N) : exp (U V) ≤ L * ∑ k, exp (A k V) := by
    obtain ⟨k, hk⟩ := norm_sq_max_coordinate ((∑ j, X (V j)) + d)
    have hle : U V ≤ B ^ 2 / (32 * D ^ 2) + A k V := by
      by_cases hv : V ∈ S
      · have hd' : |d k| ≤ B := by
          rw [← Real.norm_eq_abs]
          exact (PiLp.norm_apply_le d k).trans hd
        rw [PiLp.add_apply, coord_sum] at hk
        simp only [U, A, Set.indicator_of_mem hv, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        exact single_coordinate_bound hn hD hd' hk
      · simp only [U, A, Set.indicator_of_notMem hv, add_zero]
        positivity
    refine (exp_le_exp.mpr hle).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun j => exp (A j V)) (fun _ _ => (exp_pos _).le) (mem_univ k)) hL.le
  have iZ : ∀ k ∈ univ, Integrable (Z k) := fun k _ => (hZ k).1
  have iT := tensorDensity_integrable (N := N)
    (Integrable.of_integral_ne_zero (h1.trans_ne one_ne_zero))
  have hU : Measurable U := by
    unfold U
    apply Measurable.indicator _ hS
    fun_prop
  have hdom : ∀ᵐ V ∂volume, ‖exp (U V) * tensorDensity f V‖ ≤ L * ∑ k, Z k V := by
    filter_upwards [tensorDensity_nonneg_ae (N := N) hf] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hV)]
    simpa only [mul_assoc, sum_mul, Z] using mul_le_mul_of_nonneg_right (hbound V) hV
  have iA := (integrable_finset_sum _ iZ).const_mul L
  have iu := iA.mono' (hU.exp.aestronglyMeasurable.mul iT.aestronglyMeasurable) hdom
  refine ⟨iu, (integral_mono_ae iu iA (hdom.mono fun _ hx => (le_abs_self _).trans hx)).trans ?_⟩
  rw [integral_const_mul, integral_finset_sum _ iZ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun k _ => (hZ k).2)) hL.le).trans_eq ?_
  simp [fixedPartitionBound, L, nsmul_eq_mul]
  ring

end FengWangKac
