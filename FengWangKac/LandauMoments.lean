import FengWangKac.LandauMomentsFlux
import FengWangKac.ClassicalEstimates

/-!
# Momentum and kinetic energy of the classical Landau trajectory

The scalar collision invariants have zero derivative after spatial
integration. The common Gaussian envelope controls the integral through
the initial endpoint. Conservation gives the momentum and energy
normalizations used in the entropy dissipation estimate of Section 6.
-/

noncomputable section

open MeasureTheory Real Metric Filter Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace FengWangKac.ClassicalInputs

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ}
  {ψ : Velocity → ℝ} {B : ℝ}

private theorem moment_bound (h : ClassicalInputs a b u) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 ≤ t) :
    ∀ᵐ v ∂volume, ‖ψ v * u t v‖ ≤ entropyEnvelope B b.A b.α v := by
  filter_upwards [h.upper t ht] with v hv
  rw [norm_mul,Real.norm_of_nonneg (h.pos t ht v).le]
  exact mul_le_mul (hψ.growth v) hv (h.pos t ht v).le (mul_nonneg hψ.nonneg (sq_nonneg _))

theorem moment_integrable (h : ClassicalInputs a b u) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun v => ψ v * u t v) :=
  (integrable_entropyEnvelope b.α_pos B b.A).mono'
    (hψ.diff.continuous.mul (h.continuous t ht)).aestronglyMeasurable (h.moment_bound hψ t ht)

private theorem moment_continuous (h : ClassicalInputs a b u) (hψ : LandauMoment ψ B) :
    ContinuousOn (fun t => ∫ v, ψ v * u t v) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun t v => ψ v * u t v)
    (fun t ht => (h.moment_integrable hψ t ht).aestronglyMeasurable)
    (fun t ht => h.moment_bound hψ t ht) (integrable_entropyEnvelope b.α_pos B b.A) ?_
  filter_upwards with v
  exact continuousOn_const.mul (h.time_continuous v)

/-- For each positive time the derivative is zero. All domination and
integrability assertions follow from the one-particle data. -/
theorem moment_derivative (h : ClassicalInputs a b u) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => ∫ v, ψ v * u s v) 0 t := by
  obtain ⟨l,hl,L,hL,hp⟩ := ClassicalInputs.profiles a b
  have hf (s : ℝ) (hs : 0 < s) := hp u h s hs.le
  have hd (s : ℝ) (hs : 0 < s) := (h.space s hs).differentiable (by norm_num)
  let F := fun s v => ψ v * u s v
  let F' := fun s v => ψ v * velocityDivergence (landauMassFlux (u s)) v
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    linarith
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (h.moment_integrable hψ s hs.le).aestronglyMeasurable
  have henv := integrable_entropyEnvelope ((hf t ht).fluxWeight hl hL).pos B
    (3 * massFluxScale b.G b.H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  obtain ⟨hi,hzero⟩ := hψ.divergence_zero (h.flux t ht) hl hL (hf t ht) (hd t ht)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := t) ht hmeas
    (h.moment_integrable hψ t ht.le) hi.aestronglyMeasurable
    (ae_of_all _ fun v s hs => hψ.rate_bound (h.flux s (ht' s hs))
      ((hf s (ht' s hs)).fluxWeight hl hL) (hd s (ht' s hs)) (hf s (ht' s hs)).pos v)
    henv (ae_of_all _ fun v s hs => (h.divergence s (ht' s hs) v).const_mul (ψ v))
  have hz : (∫ v, F' t v) = 0 := hzero
  exact hz ▸ he.2

/-- A scalar invariant is conserved from the initial time. -/
theorem moment_eq_initial (h : ClassicalInputs a b u) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 ≤ t) : (∫ v, ψ v * u t v) = ∫ v, ψ v * u 0 v := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  let m := fun s => ∫ v, ψ v * u s v
  have hc : ContinuousOn m (Icc 0 t) := (h.moment_continuous hψ).mono (fun _ hv => hv.1)
  have hd : DifferentiableOn ℝ m (Ioo 0 t) :=
    fun s hs => (h.moment_derivative hψ s hs.1).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m ht hc hd
  have hz : deriv m s = 0 := (h.moment_derivative hψ s hs.1).deriv
  rw [hz,sub_zero,eq_div_iff ht.ne',zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem momentum_int (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => u t v • v) := by
  refine (integrable_entropyEnvelope b.α_pos 1 b.A).mono'
    ((h.continuous t ht).smul continuous_id).aestronglyMeasurable ?_
  filter_upwards [h.upper t ht] with v hv
  rw [norm_smul,Real.norm_of_nonneg (h.pos t ht v).le,mul_comm]
  have hnorm := (norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0 : ℕ)))
  rw [entropyEnvelope,one_mul]
  exact mul_le_mul hnorm hv (h.pos t ht v).le (sq_nonneg _)

/-- The zero-mean normalization propagates as a vector identity. -/
theorem momentum (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, u t v • v) = 0 := by
  have he (p : Velocity) (s : ℝ) (hs : 0 ≤ s) :
      ⟪p,∫ v, u s v • v⟫_ℝ = ∫ v, ⟪p,v⟫_ℝ * u s v := by
    have hi : ⟪p,∫ v, u s v • v⟫_ℝ = ∫ v, ⟪p,u s v • v⟫_ℝ :=
      ((innerSL ℝ p).integral_comp_comm (h.momentum_int s hs)).symm
    rw [hi]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [real_inner_smul_right,mul_comm])
  apply ext_inner_left ℝ
  intro p
  rw [he p t ht,h.moment_eq_initial (LandauMoment.linear p) t ht,
    ← he p 0 le_rfl,h.initial.momentum]

theorem energy_int (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => ‖v‖ ^ 2 * u t v) := h.moment_integrable LandauMoment.kinetic t ht

/-- Conservation of the full second moment in dimension three. -/
theorem energy (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, ‖v‖ ^ 2 * u t v) = 3 :=
  (h.moment_eq_initial LandauMoment.kinetic t ht).trans h.initial.energy

end FengWangKac.ClassicalInputs
