import FengWangKac.SharpPowerDiagonal

/-!
# Integrating the local density decomposition
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace FengWangKac.Sharp.PowerLocal

variable {N : ℕ} {G w : ℝ → Configuration N → ℝ}
  {U : ℝ → Configuration N → Configuration N}
  {F : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {p v M a D B s T : ℝ} {K : Set (Configuration N)}

private theorem support_integral {f χ : Configuration N → ℝ}
    (h : ∀ V, V ∉ tsupport χ → f V = 0) (hk : tsupport χ ⊆ K) :
    (∫ V in tsupport χ, f V) = ∫ V in K, f V := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun V hv =>
    h V (fun hx => hv (hk hx))).symm

theorem evolution_eq (hG : PowerReference G U w T) (hs : s ∈ Ioc 0 T)
    (h : Spatial F (G s) A (U s) (w s) K D a M)
    (hK : IsCompact K) (hk : lowEnergy (B + 1) N ⊆ K) (hn : 0 < N)
    (hp : p ∈ Icc 1 2) (hv : ‖v‖ ≤ D) (n : ℕ) :
    evolution (tsupport (mask B n)) (mask B n) F (G s) A (w s) p v =
      ∫ V in K, production (mask B n) F (G s) A (U s) (w s) p v V := by
  let χ : Configuration N → ℝ := mask B n
  let X := cost (multiplier χ (G s) p) (p - 1) F A
  let Y := fun V => source (χ V) (F V) (G s V) p v (w s V)
  let Z := production χ F (G s) A (U s) (w s) p v
  have hi : IntegrableOn Z K :=
    (h.production_limit hK ((low_sub B N).trans hk) hp hv).1 n
  have hsupp := (mask_support hn B n).trans hk
  have he : X =ᵐ[volume.restrict K] fun V => Y V - Z V := by
    filter_upwards [ae_restrict_of_ae h.density] with V hV
    have hh : -X V + Y V = Z V := production_eq hG hs (mask_smooth B n)
      F A (zero_lt_one.trans_le hp.1) v V hV
    linarith only [hh]
  have hy : IntegrableOn Y K := by
    have hy' := (h.forcing p hp v hv).bdd_mul' ((mask_smooth B n).continuous.aestronglyMeasurable)
      (c := 1) (ae_of_all _ fun V => by
        rw [Real.norm_of_nonneg (mask_range B n V).1]
        exact (mask_range B n V).2)
    refine hy'.congr ?_
    filter_upwards with V
    unfold Y χ source moment
    ring
  have hy' : (∫ V in tsupport χ, Y V) = ∫ V in K, Y V := by
    refine support_integral ?_ hsupp
    intro V hv
    have hz : χ V = 0 := by_contra fun hV => hv (subset_tsupport _ hV)
    simp [Y,source,moment,hz]
  have hx : (∫ V in K, X V) = ∫ V, X V := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro V hv
    have hz : V ∉ tsupport (multiplier χ (G s) p) :=
      fun h => hv (hsupp (multiplier_support _ _ _ h))
    have hz' : multiplier χ (G s) p V = 0 :=
      by_contra fun hV => hz (subset_tsupport _ hV)
    simp [X,cost,pair,KacPairLimit.cutoffField,hz',particleGradient_zero_outside hz]
  change -(∫ V, X V) + (∫ V in tsupport χ, Y V) = ∫ V in K, Z V
  rw [hy',← hx,integral_congr_ae he,integral_sub hy hi]
  ring

end FengWangKac.Sharp.PowerLocal
