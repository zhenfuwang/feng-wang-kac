import FengWangKac.IMSScore

/-!
# IMS dissipation estimate

Only the density-weighted score is assumed measurable. The collision
form is quadratic, so the dissipation density can be expressed using
this weighted score even on the zero set of the particle density.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ} {K δ C : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

private theorem measurable_pairCost (i j : Fin N) :
    Measurable (fun p : Configuration N × Configuration N => pairCost p.1 p.2 i j) := by
  have hx : Continuous (fun p : Configuration N × Configuration N => p.1 i - p.1 j) := by
    fun_prop
  have hy : Continuous (fun p : Configuration N × Configuration N => p.2 i - p.2 j) := by
    fun_prop
  have hi : Continuous (fun p : Velocity × Velocity => ⟪p.1, p.2⟫_ℝ) :=
    continuous_fst.inner continuous_snd
  exact hi.measurable.comp (hy.measurable.prodMk (hx.norm.measurable.inv.smul
    (hy.measurable.sub (((hx.inner (𝕜 := ℝ) hy).measurable.div
      (hx.norm.measurable.pow_const 2)).smul hx.measurable))))

theorem measurable_collisionForm :
    Measurable (fun p : Configuration N × Configuration N => collisionForm p.1 p.2) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    Finset.measurable_fun_sum _ fun j _ => measurable_pairCost i j).div_const _

theorem HasWeakRelativeScore.measurable_dissipation (hp : HasWeakRelativeScore F f P)
    (hF : Integrable F) : AEStronglyMeasurable (dissipationDensity F P) volume := by
  have hm : AEMeasurable (fun V => F V • P V) volume :=
    aemeasurable_pi_lambda _ fun i => (hp.integrable i).aemeasurable
  have he : dissipationDensity F P = fun V =>
      collisionForm V (F V • P V) / F V / N := by
    funext V
    rw [dissipationDensity, ims_collisionForm_smul]
    by_cases hz : F V = 0
    · simp [hz]
    field_simp
  rw [he]
  exact (((measurable_collisionForm.comp_aemeasurable
    (aemeasurable_id.prodMk hm)).div hF.aemeasurable).div_const _).aestronglyMeasurable

private theorem localized_dissipation_nonneg (h : EntropyPair F G) (ρ : Configuration N → ℝ) :
    ∀ᵐ V ∂volume, 0 ≤ dissipationDensity (imsDensity ρ F) (imsScore ρ P) V := by
  filter_upwards [h.nonneg] with V hv
  exact div_nonneg (mul_nonneg (collisionForm_nonneg _ _)
    (div_nonneg (mul_nonneg (sq_nonneg _) hv) (imsMass_nonneg h.nonneg ρ))) (Nat.cast_nonneg _)

namespace SmoothPartition

theorem dissipation_density_balance (s : SmoothPartition f δ C ρ σ)
    (h : EntropyPair F G) (P : Configuration N → Configuration N) :
    ∀ᵐ V ∂volume,
      imsMass ρ F * dissipationDensity (imsDensity ρ F) (imsScore ρ P) V +
      imsMass σ F * dissipationDensity (imsDensity σ F) (imsScore σ P) V =
      dissipationDensity F P V +
        4 * (collisionForm V (fun i => particleGradient ρ i V) +
          collisionForm V (fun i => particleGradient σ i V)) * F V / N := by
  filter_upwards [imsDensity_weighted h s.smooth₀.continuous s.square_sum,
    imsDensity_weighted h s.smooth₁.continuous (fun V => (add_comm _ _).trans (s.square_sum V))]
    with V h₀ h₁
  unfold dissipationDensity
  rw [← mul_div_assoc, ← mul_div_assoc, mul_left_comm (imsMass ρ F),
    mul_left_comm (imsMass σ F), h₀, h₁]
  have he := congrArg (fun x : ℝ => x * F V / N) (s.collision_balance P V)
  convert he using 1 <;> ring

theorem dissipation_density_le (s : SmoothPartition f δ C ρ σ) (h : EntropyPair F G)
    (P : Configuration N → Configuration N) :
    ∀ᵐ V ∂volume,
      imsMass ρ F * dissipationDensity (imsDensity ρ F) (imsScore ρ P) V +
      imsMass σ F * dissipationDensity (imsDensity σ F) (imsScore σ P) V ≤
      dissipationDensity F P V + (4 * C / (N : ℝ) ^ 2) * F V := by
  filter_upwards [s.dissipation_density_balance h P, h.nonneg] with V he hv
  rw [he]
  refine add_le_add le_rfl ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (s.collision V) (by norm_num : (0 : ℝ) ≤ 4)) hv)
      (Nat.cast_nonneg N)).trans_eq ?_
  ring

end SmoothPartition

private theorem ims_integrable_of_le (hp : HasWeakRelativeScore F f P) (h : EntropyPair F G)
    (hs : Function.support F ⊆ lowEnergy K N) (hg : Continuous (logGradient f))
    (hr : ContDiff ℝ ∞ ρ) {U : Configuration N → ℝ} (hu : Integrable U)
    (hle : ∀ᵐ V ∂volume, imsMass ρ F * dissipationDensity (imsDensity ρ F) (imsScore ρ P) V ≤ U V) :
    Integrable (dissipationDensity (imsDensity ρ F) (imsScore ρ P)) := by
  by_cases hz : imsMass ρ F = 0
  · unfold dissipationDensity imsDensity localizedDensity
    simp [hz]
  have hi := imsDensity_integrable h.integrable_left hs hr.continuous
  have hm := (hp.ims h.integrable_left hs hg hr).measurable_dissipation hi
  have hpos := lt_of_le_of_ne (imsMass_nonneg h.nonneg ρ) (Ne.symm hz)
  refine (hu.div_const (imsMass ρ F)).mono' hm ?_
  filter_upwards [hle, localized_dissipation_nonneg (P := P) h ρ] with V hv hv'
  rw [Real.norm_of_nonneg hv', le_div_iff₀ hpos, mul_comm]
  exact hv

/-- The error is of order N⁻² in normalized relative dissipation. The
two localized dissipation integrals are finite even at zero branch mass. -/
theorem SmoothPartition.dissipation_le (s : SmoothPartition f δ C ρ σ)
    (h : EntropyPair F G) (hs : Function.support F ⊆ lowEnergy K N)
    (hg : Continuous (logGradient f)) (hp : HasWeakRelativeScore F f P)
    (hi : Integrable (dissipationDensity F P)) :
    Integrable (dissipationDensity (imsDensity ρ F) (imsScore ρ P)) ∧
    Integrable (dissipationDensity (imsDensity σ F) (imsScore σ P)) ∧
    imsMass ρ F * dissipation (imsDensity ρ F) (imsScore ρ P) +
      imsMass σ F * dissipation (imsDensity σ F) (imsScore σ P) ≤
      dissipation F P + 4 * C / (N : ℝ) ^ 2 := by
  let B := 4 * C / (N : ℝ) ^ 2
  have hu := hi.add (h.integrable_left.const_mul B)
  have hle := s.dissipation_density_le h P
  have hr := ims_integrable_of_le hp h hs hg s.smooth₀ hu (by
    filter_upwards [hle, localized_dissipation_nonneg (P := P) h σ] with V hv hv'
    exact (le_add_of_nonneg_right (mul_nonneg (imsMass_nonneg h.nonneg σ) hv')).trans hv)
  have ht := ims_integrable_of_le hp h hs hg s.smooth₁ hu (by
    filter_upwards [hle, localized_dissipation_nonneg (P := P) h ρ] with V hv hv'
    exact (le_add_of_nonneg_left (mul_nonneg (imsMass_nonneg h.nonneg ρ) hv')).trans hv)
  refine ⟨hr,ht,?_⟩
  have he := integral_mono_ae
    ((hr.const_mul (imsMass ρ F)).add (ht.const_mul (imsMass σ F))) hu hle
  rw [integral_add' (hr.const_mul _) (ht.const_mul _),
    integral_add' hi (h.integrable_left.const_mul B),
    integral_const_mul, integral_const_mul, integral_const_mul, h.mass, mul_one] at he
  exact he

end FengWangKac
