import FengWangKac.LocalLandauEntropy
import FengWangKac.LandauMomentsFlux

/-!
# Momentum and kinetic energy under finite-time estimates

The scalar collision invariants are continuous through zero on each
finite interval. Their derivatives vanish at positive times by the
divergence formulation, so they retain their initial values for all time.
-/

noncomputable section
open MeasureTheory Real Metric Filter Set InnerProductSpace
open scoped Topology InnerProductSpace

namespace FengWangKac.LocalLandauInputs

variable {D : Prop} {a : InitialBounds} {u : ℝ → Velocity → ℝ} {ψ : Velocity → ℝ} {B : ℝ}

private theorem moment_bound {f : Velocity → ℝ} {l L : ℝ} (hψ : LandauMoment ψ B)
    (hg : GaussianProfile l L f) :
    ∀ᵐ v ∂volume, ‖ψ v * f v‖ ≤ entropyEnvelope B L l v := by
  filter_upwards [hg.upper] with v hv
  rw [norm_mul, Real.norm_of_nonneg (hg.pos v).le]
  exact mul_le_mul (hψ.growth v) hv (hg.pos v).le (mul_nonneg hψ.nonneg (sq_nonneg _))

theorem moment_integrable (h : LocalLandauInputs a u D) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 ≤ t) : Integrable (fun v => ψ v * u t v) := by
  obtain ⟨l,hl,L,_,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  exact (integrable_entropyEnvelope hl B L).mono'
    (hψ.diff.continuous.mul (h.continuous t ht)).aestronglyMeasurable
    (moment_bound hψ (hp t ht (by linarith)))

theorem moment_continuous (h : LocalLandauInputs a u D) (hψ : LandauMoment ψ B)
    (T : ℝ) (hT : 0 < T) : ContinuousOn (fun t => ∫ v, ψ v * u t v) (Icc 0 T) := by
  obtain ⟨l,hl,L,_,_,_,hp,_⟩ := h.profile T hT
  refine continuousOn_of_dominated (F := fun t v => ψ v * u t v)
    (fun t ht => (h.moment_integrable hψ t ht.1).aestronglyMeasurable)
    (fun t ht => moment_bound hψ (hp t ht.1 ht.2)) (integrable_entropyEnvelope hl B L) ?_
  filter_upwards with v
  exact continuousOn_const.mul ((h.time_continuous v).mono fun _ ht => ht.1)

theorem moment_derivative (h : LocalLandauInputs a u D) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 < t) : HasDerivAt (fun s => ∫ v, ψ v * u s v) 0 t := by
  obtain ⟨l,hl,L,hL,G,H,hb⟩ := h.nearby t ht
  obtain ⟨hp,hf,hd⟩ := hb t (mem_ball_self ht)
  let F := fun s v => ψ v * u s v
  let F' := fun s v => ψ v * velocityDivergence (landauMassFlux (u s)) v
  have ht' (s : ℝ) (hs : s ∈ ball t t) : 0 < s := by
    rw [mem_ball,Real.dist_eq,abs_lt] at hs
    linarith
  have hmeas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (h.moment_integrable hψ s hs.le).aestronglyMeasurable
  have henv := integrable_entropyEnvelope (hp.fluxWeight hl hL).pos B
    (3 * massFluxScale G H (L * exp (l / 3) / (l / 3)) (2 * (l / 3)))
  obtain ⟨hi,hzero⟩ := hψ.divergence_zero hf hl hL hp hd
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := t) ht hmeas
    (h.moment_integrable hψ t ht.le) hi.aestronglyMeasurable
    (ae_of_all _ fun v s hs => hψ.rate_bound (hb s hs).2.1
      ((hb s hs).1.fluxWeight hl hL) (hb s hs).2.2 (hb s hs).1.pos v)
    henv (ae_of_all _ fun v s hs => (h.divergence s (ht' s hs) v).const_mul (ψ v))
  have hz : (∫ v, F' t v) = 0 := hzero
  exact hz ▸ he.2

/-- A scalar invariant is conserved from the initial time. -/
theorem moment_eq_initial (h : LocalLandauInputs a u D) (hψ : LandauMoment ψ B)
    (t : ℝ) (ht : 0 ≤ t) : (∫ v, ψ v * u t v) = ∫ v, ψ v * u 0 v := by
  rcases ht.eq_or_lt with rfl | ht
  · rfl
  let m := fun s => ∫ v, ψ v * u s v
  have hc : ContinuousOn m (Icc 0 t) := h.moment_continuous hψ t ht
  have hd : DifferentiableOn ℝ m (Ioo 0 t) :=
    fun s hs => (h.moment_derivative hψ s hs.1).differentiableAt.differentiableWithinAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m ht hc hd
  have hz : deriv m s = 0 := (h.moment_derivative hψ s hs.1).deriv
  rw [hz,sub_zero,eq_div_iff ht.ne',zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem momentum_int (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => u t v • v) := by
  obtain ⟨l,hl,L,_,_,_,hp,_⟩ := h.profile (t+1) (by linarith)
  refine (integrable_entropyEnvelope hl 1 L).mono'
    ((h.continuous t ht).smul continuous_id).aestronglyMeasurable ?_
  filter_upwards [(hp t ht (by linarith)).upper] with v hv
  rw [norm_smul,Real.norm_of_nonneg (h.pos t ht v).le,mul_comm]
  have hnorm := (norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0 : ℕ)))
  rw [entropyEnvelope,one_mul]
  exact mul_le_mul hnorm hv (h.pos t ht v).le (sq_nonneg _)

/-- The zero-mean normalization propagates as a vector identity. -/
theorem momentum_of_initial (h : LocalLandauInputs a u D)
    (hm : (∫ v, u 0 v • v) = 0) (t : ℝ) (ht : 0 ≤ t) :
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
    ← he p 0 le_rfl,hm]

theorem momentum (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, u t v • v) = 0 := h.momentum_of_initial h.initial.momentum t ht

theorem energy_int (h : LocalLandauInputs a u D) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => ‖v‖ ^ 2 * u t v) := h.moment_integrable LandauMoment.kinetic t ht

/-- Conservation of the full second moment in dimension three. -/
theorem energy (h : LocalLandauInputs a u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, ‖v‖ ^ 2 * u t v) = 3 :=
  (h.moment_eq_initial LandauMoment.kinetic t ht).trans h.initial.energy

end FengWangKac.LocalLandauInputs
