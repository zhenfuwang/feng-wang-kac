import FengWangKac.BoltzmannHSLjLimit

/-! # Uniform L¹ continuity of reflected collisions in the soft exponent -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open Sums
open Decay

variable {b : Angular} {γ ε M L s t a : ℝ}
variable {g : Velocity → ℝ} {p : Pair} {v w : Velocity}


namespace Exponent

theorem paired_factor (b : Angular) (s : ℝ) (g : Velocity → ℝ) (p : Pair) :
    Decay.paired (full b s) g g p = speed p ^ s * Decay.paired (full b 0) g g p := by
  have he (σ : Direction) : Decay.flux (full b s) g g p σ =
      speed p ^ s * Decay.flux (full b 0) g g p σ := by
    by_cases hp : speed p = 0
    · simp [Decay.flux, full, isotropic, hp]
    rw [Decay.flux, Decay.flux, full_eq hp, full_eq hp, Real.rpow_zero]
    ring
  unfold Decay.paired
  simp_rw [he, integral_const_mul]
  ring

theorem paired_coefficient (hb : b.Folded) (hg : Second 8 g M) (p : Pair) :
    ‖Decay.paired (full b 0) g g p‖ ≤ coefficient M b p := by
  have hh := norm_integral_le_of_norm_le ((b.second_integrable (incoming p)).const_mul _)
    (ae_of_all _ (Second.angular (k := 4) hg hg hb
      (γ := 0) (W := full b 0) (fun _ => le_rfl) p))
  rw [integral_const_mul, b.second_integral, Real.rpow_zero, mul_one] at hh
  rw [Decay.paired, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans hh

theorem paired_difference (hb : b.Folded) (hg : Second 8 g M) (γ s : ℝ) (p : Pair) :
    ‖Decay.paired (full b s) g g p - Decay.paired (full b γ) g g p‖ ≤ discrepancy M b γ s p := by
  rw [paired_factor, paired_factor b γ, ← sub_mul, norm_mul, discrepancy, envelope, envelope,
    ← sub_mul, abs_mul, abs_of_nonneg (coefficient_nonneg M b p), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (paired_coefficient hb hg p) (abs_nonneg _)

theorem distance_le (hb : b.Folded) (hγ : VerySoft γ) (hs : VerySoft s)
    (hg : Second 8 g M) :
    velocityL1 (collision (full b s) g g) (collision (full b γ) g g) ≤
      ∫ p, discrepancy M b γ s p ∂(volume.prod volume) := by
  have hi (t : ℝ) (ht : VerySoft t) := Second.collision_int (k := 4) hg hg hb ht
    (W := full b t) (fun _ => le_rfl) le_rfl
  have hj (t : ℝ) (ht : VerySoft t) := Second.paired_int (k := 4) hg hg hb ht
    (W := full b t) (fun _ => le_rfl) le_rfl
  have hd := discrepancy_int hγ hs M b
  rw [velocityL1, integral_prod _ hd]
  refine integral_mono ((hi s hs).sub' (hi γ hγ)).abs hd.integral_prod_left ?_
  intro v
  change |collision (full b s) g g v - collision (full b γ) g g v| ≤ _
  rw [← Real.norm_eq_abs, collision, collision, ← integral_sub (hj s hs v) (hj γ hγ v)]
  exact norm_integral_le_of_norm_le (discrepancy_section hγ hs M b v)
    (ae_of_all _ fun w => paired_difference hb hg γ s (v,w))

end Exponent

/-- The exponent can vary near the cutoff-free reference equation uniformly
on the whole ball of polynomially decaying second differences. -/
theorem exponent_continuity (hb : b.Folded) (hγ : VerySoft γ) (M : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Ioc (-3 : ℝ) (-2)] γ, ∀ g, Second 8 g M →
      velocityL1 (collision (full b s) g g) (collision (full b γ) g g) ≤ ε := by
  filter_upwards [self_mem_nhdsWithin,
    (Exponent.discrepancy_limit hγ M b).eventually (gt_mem_nhds hε)] with s hs hs'
  intro g hg
  exact (Exponent.distance_le hb hγ hs hg).trans (le_of_lt hs')

end Appendix
end FengWangKac.Boltzmann
