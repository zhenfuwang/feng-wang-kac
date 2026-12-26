import FengWangKac.KacFisherPropagationResolvent
import FengWangKac.KacFisherPropagationDissipation

/-!
# A Fisher-contractive implicit step in the relative velocity

The angular sign is tested against the logarithm of the **output**.
The convex tangent inequality then gives an exact one-step comparison,
without differentiating the solution in time or assuming estimates on
a smooth time evolution.
-/

noncomputable section
open MeasureTheory Real
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation
open Rotation Bernstein

variable {f g ρ : Velocity → ℝ} {s h : ℝ}

def fisher (f : Velocity → ℝ) (x : Velocity) := ‖logGradient f x‖ ^ 2 * f x

theorem fisher_continuous (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) :
    Continuous (fisher f) :=
  ((smooth_gradient (hf.log fun x => (hp x).ne')).continuous.norm.pow 2).mul hf.continuous

theorem tangent_gap (L : Velocity → ℝ) (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (x : Velocity) :
    fisher f x - tangent L f x = ‖gradient L x - logGradient f x‖ ^ 2 * f x := by
  rw [fisher,tangent,metric,metric,real_inner_self_eq_norm_sq,
    gradient_eq_density_smul_logGradient (hf.differentiable (by simp)) hp,
    real_inner_smul_right,norm_sub_sq_real]
  ring

theorem tangent_self (hf : ContDiff ℝ ∞ f) (hp : ∀ x, 0 < f x) (x : Velocity) :
    tangent (logDensity f) f x = fisher f x := by
  have he := tangent_gap (logDensity f) hf hp x
  simp only [logGradient,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,zero_mul,sub_eq_zero] at he
  exact he.symm

theorem tangent_step (L : Velocity → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ℝ) (x : Velocity) :
    tangent L (fun y => f y - h * g y) x = tangent L f x - h * tangent L g x := by
  have he : gradient (fun y => f y - h * g y) x = gradient f x - h • gradient g x := by
    have hd : DifferentiableAt ℝ (fun y => h * g y) x :=
      (hg.differentiable (by simp) x).const_mul h
    simp only [gradient,fderiv_fun_sub (hf.differentiable (by simp) x) hd,
      fderiv_const_mul (hg.differentiable (by simp) x),map_sub,map_smulₛₗ,
      starRingEnd_apply,star_trivial]
  simp only [tangent,metric,he,inner_sub_right,real_inner_smul_right]
  ring

theorem fisher_resolvent (hw : Weight ρ) (hs : 0 < s) (hh : 0 ≤ h)
    (hg : ContDiff ℝ ∞ g) (hp : ∀ x, 0 < resolvent s h g x)
    (he : ∀ x, resolvent s h g (-x) = resolvent s h g x) :
    avg ρ (fisher g) ≤ avg ρ (fisher (resolvent s h g)) := by
  have hp' := resolvent_positive hs hh hg hp
  have he' := resolvent_even hs hh hg he
  have hf := resolvent_smooth (h := h) hs hg
  have hl : ContDiff ℝ ∞ (logDensity g) := hg.log fun x => (hp' x).ne'
  have ha := (rate_smooth hs).mul (lap_smooth hg)
  have hi := hw.int_mul (fisher_continuous hg hp')
  have hj := hw.int_mul (tangent_smooth hl ha).continuous
  have hk := hw.int_mul (fisher_continuous hf hp)
  have hd := tangent_integral_nonpos hw hs hg hp' he'
  unfold avg at *
  refine le_trans ?_ (integral_mono (hi.sub (hj.const_mul h)) hk ?_)
  · simp only [Pi.sub_apply]
    rw [integral_sub hi (hj.const_mul h),integral_const_mul,le_sub_iff_add_le]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hh hd)
  · intro x
    have ht : tangent (logDensity g) (resolvent s h g) x ≤ fisher (resolvent s h g) x := by
      rw [← sub_nonneg,tangent_gap _ hf hp]
      exact mul_nonneg (sq_nonneg _) (hp x).le
    have hu := mul_le_mul_of_nonneg_left ht (hw.nonneg x)
    unfold resolvent at hu
    rw [tangent_step _ hg ha,tangent_self hg hp',mul_sub,mul_left_comm _ h] at hu
    exact hu

/-- Existence and contraction hold for the same step for every compact
radial weight. The reference law need not be integrable on all of space. -/
theorem polynomial_step (hs : 0 < s) (hh : 0 ≤ h) (hf : f ∈ coordinateAlgebra)
    (hp : ∀ x, 0 < f x) (he : ∀ x, f (-x) = f x) :
    ∃ g : Velocity → ℝ, ContDiff ℝ ∞ g ∧ resolvent s h g = f ∧
      (∀ x, 0 < g x) ∧ (∀ x, g (-x) = g x) ∧
      (∀ x, ∃ y z, ‖y‖ = ‖x‖ ∧ ‖z‖ = ‖x‖ ∧ f y ≤ g x ∧ g x ≤ f z) ∧
      ∀ ρ, Weight ρ → avg ρ (fisher g) ≤ avg ρ (fisher f) := by
  obtain ⟨g,hg,rfl⟩ := exists_resolvent hs hh (even_expansion hf) he
  refine ⟨g,hg,rfl,resolvent_positive hs hh hg hp,resolvent_even hs hh hg he,fun x => ?_,
    fun _ hw => fisher_resolvent hw hs hh hg hp he⟩
  obtain ⟨y,hy,hy'⟩ := resolvent_lower hs hh hg x
  obtain ⟨z,hz,hz'⟩ := resolvent_upper hs hh hg x
  exact ⟨y,z,hy,hz,hy',hz'⟩

end FengWangKac.KacFisherPropagation
