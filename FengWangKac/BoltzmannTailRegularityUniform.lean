import FengWangKac.BoltzmannTailRegularityPointwise
import FengWangKac.BoltzmannThermalDerivatives
import FengWangKac.BoltzmannMatchingKernel

/-! # Uniform convergence in the velocity variable to the Maxwellian -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open Spatial Comparison EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

theorem thermal_lipschitz (h : 0 < a) (w : Velocity) :
    ∃ C ≥ (0:ℝ), ∀ x y, |thermal a w x - thermal a w y| ≤ C*‖x-y‖ := by
  have ht := Boltzmann.thermal_test h
  refine ⟨_,ht.nonneg,fun x y => ?_⟩
  simpa only [Real.norm_eq_abs,thermal,sub_zero,sub_sub_sub_cancel_right] using
    ht.first_difference (x-w) (y-w)

theorem gap_estimate (hf : Density f) (hg : Density g) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hd : 0 < δ) (hf' : ∀ x y, |f x - f y| ≤ K*‖x-y‖^δ)
    (hg' : ∀ x y, |g x - g y| ≤ C*‖x-y‖)
    (hr : 0 < r) (x : Velocity) :
    |f x-g x| ≤ K*r^δ + C*r + velocityL1 f g / (π*4/3*r^3) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  let B := closedBall x r
  have hi := (hf.integrable.sub hg.integrable).abs
  have hm : (∫ _ in B, |f x-g x|-(K*r^δ+C*r)) ≤ ∫ y in B, |f y-g y| := by
    refine integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne)
      hi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    have h : ‖x-y‖ ≤ r := by rw [norm_sub_rev,← dist_eq_norm]; exact hy
    have h₁ := (abs_le.mp ((hf' x y).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h hd.le) hK)))
    have h₂ := abs_le.mp ((hg' x y).trans (mul_le_mul_of_nonneg_left h hC))
    have h₃ := abs_le.mp (le_refl |f y-g y|)
    rw [sub_le_iff_le_add,abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]
  unfold B at hm
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball x hr.le,mul_comm] at hm
  exact hm.trans (setIntegral_le_integral hi (ae_of_all _ fun _ => abs_nonneg _))

theorem uniform_density (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : δ ∈ Ioo ν₀ 1) (hK : 1 ≤ K) (hp : Spatial.Pointwise b γ ν₀ δ u (Ici T) K) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x, |field u t x - equilibriumDensity f x| ≤ ε := by
  obtain ⟨C,hC,hc⟩ := thermal_lipschitz S.heat (bulk f)
  have hδ := hb.exponent.1.trans hd.1
  have he : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hr₁,hr₂⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
    ((small_cost hδ he K).and (small_cost zero_lt_one he C))).exists
  rw [Real.rpow_one] at hr₂
  have hh := (hl.relaxes hb).2.div_const (π*4/3*r^3)
  rw [zero_div] at hh
  filter_upwards [eventually_ge_atTop T,hh.eventually (ge_mem_nhds he)] with t ht hh'
  intro x
  have hg := thermal_density S.heat (bulk f)
  have hg' : Density (equilibriumDensity f) := ⟨(continuous_thermal _ _).measurable,
    fun v => (hg.pos v).le,hg.integrable,hg.mass⟩
  obtain ⟨hf,heq⟩ := hp.density t ht
  have he' : velocityL1 (field u t) (equilibriumDensity f) = velocityL1 (u t) (equilibriumDensity f) :=
    integral_congr_ae (heq.mono fun _ h => by simp only [h])
  refine (gap_estimate hf hg' (zero_le_one.trans hK) hC hδ (fun x y => ?_) hc hr.1 x).trans ?_
  · simpa only [sub_self,abs_zero,add_zero] using (hp.regularity t ht t ht x y).1
  rw [he']
  linarith only [hh',hr₁,hr₂]

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
