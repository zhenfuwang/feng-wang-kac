import FengWangKac.SharpFirstWeak
import FengWangKac.BernsteinMixed
import FengWangKac.LogGenerator

/-!
# Additive tests for the first marginal

A scalar velocity test is the logarithm of a positive function. The
logarithm of the corresponding tensor is the sum of the coordinate
tests. No probability normalization is required of this auxiliary function.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.First

variable {n : ℕ} {F : Configuration n → ℝ} {ψ g : Velocity → ℝ}

def weight (ψ : Velocity → ℝ) (v : Velocity) := exp (ψ v)

theorem weight_pos (ψ : Velocity → ℝ) (v : Velocity) : 0 < weight ψ v := exp_pos _

theorem weight_gradient (ψ : Velocity → ℝ) : logGradient (weight ψ) = gradient ψ := by
  have h : logDensity (weight ψ) = ψ := funext fun v => log_exp _
  rw [logGradient,h]

theorem log_weight (ψ : Velocity → ℝ) (V : Configuration n) :
    logTensor (weight ψ) V = ∑ i, ψ (V i) := by
  rw [logTensor,tensorDensity,Real.log_prod _ _ (fun i _ => (weight_pos ψ (V i)).ne')]
  simp only [weight,log_exp]

theorem log_weight_smooth (hs : ContDiff ℝ ∞ ψ) (n : ℕ) :
    ContDiff ℝ ∞ (logTensor (N := n) (weight ψ)) := by
  rw [show logTensor (N := n) (weight ψ) = fun V => ∑ i, ψ (V i) from funext (log_weight ψ)]
  exact ContDiff.sum (fun i _ => hs.comp (contDiff_apply ℝ Velocity i))

theorem log_weight_integrable (hi : Integrable F) (hc : Continuous ψ)
    (hk : HasCompactSupport ψ) : Integrable (fun V => logTensor (weight ψ) V * F V) := by
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuous hc
  simp_rw [log_weight,sum_mul]
  exact integrable_finset_sum _ fun i _ => hi.bdd_mul
    (hc.comp (continuous_apply i)).aestronglyMeasurable ⟨B,fun _ => hb _⟩

theorem additive (hn : 1 ≤ n) (hi : Integrable F) (he : ExchangeableDensity F)
    (hg : g =ᵐ[volume] oneVelocity hn F) (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∫ V, logTensor (weight ψ) V * F V) = n * ∫ v, ψ v * g v := by
  obtain ⟨B,hb⟩ := hk.exists_bound_of_continuous hc
  have h (i : Fin n) : Integrable (fun V => ψ (V i) * F V) :=
    hi.bdd_mul (hc.comp (continuous_apply i)).aestronglyMeasurable ⟨B,fun _ => hb _⟩
  have hu (i : Fin n) : (∫ V, ψ (V i) * F V) = ∫ v, ψ v * g v := by
    let σ := Equiv.swap (firstIndex hn) i
    have hm := volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl Velocity)
      (MeasurePreserving.id volume)
    calc
      _ = ∫ V, ψ (V (firstIndex hn)) * F V := by
        refine Eq.trans ?_ (hm.integral_comp' _)
        apply integral_congr_ae
        filter_upwards [he σ] with V hv
        change ψ (V i) * F V = ψ (V (σ (firstIndex hn))) * F (V ∘ σ)
        rw [hv,show σ (firstIndex hn) = i from Equiv.swap_apply_left _ _]
      _ = _ := by
        rw [← oneVelocity_test hn (h _)]
        apply integral_congr_ae
        filter_upwards [hg] with v hv
        rw [hv]
  simp_rw [log_weight,sum_mul]
  rw [integral_finset_sum _ (fun i _ => h i)]
  simp only [hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end FengWangKac.Sharp.First
