import FengWangKac.IMSScore
import FengWangKac.Exceptional

/-!
# Exact IMS identity for the small-velocity defect

The defect is linear in the density-weighted score. The derivatives of
the two localization weights cancel before integration. Branches of
zero probability contribute zero to the weighted sum.
-/

noncomputable section

open MeasureTheory Real Finset
open scoped InnerProductSpace ContDiff

namespace FengWangKac

variable {N : ℕ} {F G ρ σ : Configuration N → ℝ} {K δ C R g h : ℝ}
  {P : Configuration N → Configuration N} {f : Velocity → ℝ}

theorem imsDensity_lowEnergy (ρ : Configuration N → ℝ)
    (hs : Function.support F ⊆ lowEnergy K N) :
    Function.support (imsDensity ρ F) ⊆ lowEnergy K N :=
  fun _ hv => hs ((imsDensity_support ρ F hv).1)

private theorem score_pairing (s : SmoothPartition f δ C ρ σ) (hF : EntropyPair F G)
    (i : Fin N) (X : Configuration N → Velocity)
    (h₀ : Integrable (fun V => ⟪imsScore ρ P V i, X V⟫_ℝ * imsDensity ρ F V))
    (h₁ : Integrable (fun V => ⟪imsScore σ P V i, X V⟫_ℝ * imsDensity σ F V)) :
    (∫ V, ⟪P V i, X V⟫_ℝ * F V) =
      imsMass ρ F * (∫ V, ⟪imsScore ρ P V i, X V⟫_ℝ * imsDensity ρ F V) +
      imsMass σ F * (∫ V, ⟪imsScore σ P V i, X V⟫_ℝ * imsDensity σ F V) := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (h₀.const_mul _) (h₁.const_mul _)]
  apply integral_congr_ae
  filter_upwards [imsDensity_weighted hF s.smooth₀.continuous s.square_sum,
    imsDensity_weighted hF s.smooth₁.continuous (fun V => (add_comm _ _).trans (s.square_sum V))]
    with V hρ hσ
  rw [mul_left_comm (imsMass ρ F), mul_left_comm (imsMass σ F), hρ, hσ,
    mul_left_comm _ (ρ V ^ 2), mul_left_comm _ (σ V ^ 2),
    ← mul_assoc, ← mul_assoc, ← add_mul, ← real_inner_smul_left, ← real_inner_smul_left,
    ← inner_add_left, s.score_balance]

theorem SmoothPartition.defect_balance (s : SmoothPartition f δ C ρ σ)
    (hF : EntropyPair F G) (hs : Function.support F ⊆ lowEnergy K N)
    (hb : FluxBounds f g h) (hp : HasWeakRelativeScore F f P)
    (hJ : ContDiff ℝ 1 (smallMeanFlux f R)) :
    integratedFluxDefect F P (smallFlux f R) (smallMeanFlux f R) =
    imsMass ρ F * integratedFluxDefect (imsDensity ρ F) (imsScore ρ P)
      (smallFlux f R) (smallMeanFlux f R) +
    imsMass σ F * integratedFluxDefect (imsDensity σ F) (imsScore σ P)
      (smallFlux f R) (smallMeanFlux f R) := by
  have hI {r : Configuration N → ℝ} (hr : ContDiff ℝ ∞ r) (i : Fin N) :
      Integrable (fun V => ⟪imsScore r P V i, smallFluxTest f R V i⟫_ℝ * imsDensity r F V) :=
    (hp.ims hF.integrable_left hs hb.diff.continuous hr).integrable_small_test
      (imsDensity_integrable hF.integrable_left hs hr.continuous) (imsDensity_lowEnergy r hs)
      hb hJ i
  unfold integratedFluxDefect
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, mul_neg, mul_neg, ← neg_add, mul_sum,
    mul_sum, ← sum_add_distrib]
  congr 2
  exact sum_congr rfl fun i _ => score_pairing s hF i (fun V => smallFluxTest f R V i)
    (hI s.smooth₀ i) (hI s.smooth₁ i)

end FengWangKac
