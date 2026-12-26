import FengWangKac.SmoothPartitionGradient
import FengWangKac.SmoothPartitionAngle

/-!
# Existence of the smooth partition of Section 5.3

The angle is evaluated at the difference of the empirical vector and the
limiting mean. Its derivative bound does not depend on this translation.
Consequently the same collision constant works for every reference law.
-/

noncomputable section

open Real
open scoped ContDiff

namespace FengWangKac

variable {N : ℕ} {δ : ℝ}

/-- The explicit good and exceptional cutoffs. -/
def goodPartition (δ : ℝ) (f : Velocity → ℝ) (V : Configuration N) :=
  goodWindow δ (macroEmpirical V - macroMean f)

def badPartition (δ : ℝ) (f : Velocity → ℝ) (V : Configuration N) :=
  badWindow δ (macroEmpirical V - macroMean f)

/-- The good cutoff becomes zero at radius 3δ/2. Thus its closed support
still lies inside the open good region at radius 2δ. -/
theorem goodPartition_tsupport (hδ : 0 < δ) (f : Velocity → ℝ) :
    tsupport (goodPartition δ f) ⊆ goodConfigurations f δ N := by
  let A := {V : Configuration N | dist (macroEmpirical V) (macroMean f) ≤ 3 * δ / 2}
  have hA : IsClosed A := isClosed_le
    (continuous_macroEmpirical.dist continuous_const) continuous_const
  have hs : Function.support (goodPartition δ f) ⊆ A := by
    intro V hv
    change goodPartition δ f V ≠ 0 at hv
    change dist (macroEmpirical V) (macroMean f) ≤ 3 * δ / 2
    rw [dist_eq_norm]
    refine le_of_not_gt fun h => hv ?_
    rw [goodPartition, goodWindow, partitionAngle_plateau hδ h.le, cos_pi_div_two]
  exact (closure_minimal hs hA).trans fun _ hv =>
    lt_of_le_of_lt hv (show 3 * δ / 2 < 2 * δ by linarith)

theorem badPartition_tsupport (hδ : 0 < δ) (f : Velocity → ℝ) :
    tsupport (badPartition δ f) ⊆ badConfigurations f δ N := by
  refine closure_minimal ?_ (isClosed_le continuous_const
    (continuous_macroEmpirical.dist continuous_const))
  intro V hv
  change badPartition δ f V ≠ 0 at hv
  change δ ≤ dist (macroEmpirical V) (macroMean f)
  rw [dist_eq_norm]
  exact le_of_not_gt fun h => hv (badWindow_inner hδ h.le)

theorem smoothPartition_explicit (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ f : Velocity → ℝ,
      SmoothPartition (N := N) f δ C (goodPartition δ f) (badPartition δ f) := by
  obtain ⟨B, _, hb⟩ := momentMap_derivative_difference
  obtain ⟨D, hD, hd⟩ := partitionWindow_derivatives hδ
  refine ⟨(D * B) ^ 2 + 1, by positivity, ?_⟩
  intro N hN f
  have hs : ContDiff ℝ ∞ (fun V : Configuration N => macroEmpirical V - macroMean f) :=
    smooth_macroEmpirical.sub contDiff_const
  refine ⟨(smooth_goodWindow δ).comp hs, (smooth_badWindow δ).comp hs,
    fun _ => goodWindow_nonneg _ _, fun _ => badWindow_nonneg _ _, ?_, ?_, ?_, ?_⟩
  · intro V
    exact cos_sq_add_sin_sq _
  · intro V hv
    change goodPartition δ f V ≠ 0 at hv
    change dist (macroEmpirical V) (macroMean f) < 2 * δ
    rw [dist_eq_norm]
    exact lt_of_not_ge fun h => hv (goodWindow_outer hδ h)
  · intro V hv
    change badPartition δ f V ≠ 0 at hv
    change δ ≤ dist (macroEmpirical V) (macroMean f)
    rw [dist_eq_norm]
    exact le_of_not_gt fun h => hv (badWindow_inner hδ h.le)
  · intro V
    have hg := particleGradient_empirical_bound (smooth_goodWindow δ) (macroMean f) hD
      (fun z => (hd z).1) hb V
    have he := particleGradient_empirical_bound (smooth_badWindow δ) (macroMean f) hD
      (fun z => (hd z).2) hb V
    refine (add_le_add (collisionForm_le_of_pair_bound hN V _ hg)
      (collisionForm_le_of_pair_bound hN V _ he)).trans ?_
    have hn : (0 : ℝ) < N := by positivity
    field_simp
    linarith

/-- The partition estimate of Section 5.3 for all particle counts and
limiting means, with a constant depending only on the threshold. -/
theorem exists_smoothPartition (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ {N : ℕ}, 0 < N → ∀ f : Velocity → ℝ,
      ∃ ρ₀ ρ₁ : Configuration N → ℝ, SmoothPartition f δ C ρ₀ ρ₁ := by
  obtain ⟨C, hC, hp⟩ := smoothPartition_explicit hδ
  exact ⟨C, hC, fun hN f => ⟨_, _, hp hN f⟩⟩

end FengWangKac
