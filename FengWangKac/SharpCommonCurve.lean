import FengWangKac.SharpCommonDifference
import FengWangKac.SharpCommonLipschitz

/-!
# Continuous versions of all responses

Lipschitz representatives remove the exceptional sets in the
transported Taylor inequality. In particular the representative at
order zero has classical derivatives of every order.
-/

noncomputable section
open MeasureTheory Filter Metric
open scoped ContDiff NNReal Topology
namespace FengWangKac.Sharp.Common
open Higher HigherBernstein Bernstein

variable {n : ℕ} {hn : 1 ≤ n} {F : Configuration n → ℝ} {t : ℝ}

structure Curve (hn : 1 ≤ n) (F : Configuration n → ℝ)
    (g : Word → ℝ → Velocity → ℝ) : Prop where
  init : RegularInitial F
  lip : ∀ I, ∃ K : ℝ≥0, ∀ t, 0 ≤ t → LipschitzWith K (g I t)
  repr : ∀ I t, 0 ≤ t → ∃ X, Response t (joint I F) X ∧ g I t =ᵐ[volume] oneVelocity hn X

theorem RegularInitial.curve (h : RegularInitial F) (hn : 1 ≤ n) : ∃ g, Curve hn F g := by
  have hu (I : Word) : ∃ g : ℝ → Velocity → ℝ, (∃ K : ℝ≥0, ∀ t, 0 ≤ t → LipschitzWith K (g t)) ∧
      ∀ t, 0 ≤ t → ∃ X, Response t (joint I F) X ∧ g t =ᵐ[volume] oneVelocity hn X := by
    obtain ⟨K,hK⟩ := (h.derivative I).increments hn
    have hh (t : ℝ) (ht : 0 ≤ t) : ∃ g, LipschitzWith K g ∧
        ∃ X, Response t (joint I F) X ∧ g =ᵐ[volume] oneVelocity hn X := by
      obtain ⟨X,hX⟩ := (h.decay I).response (h.cont I) t
      obtain ⟨g,hg,he⟩ := lipschitz_repr (hX.first hn ht).integrable K (hK t ht X hX)
      exact ⟨g,hg,X,hX,he⟩
    choose! g hg using hh
    exact ⟨g,⟨K,fun t ht => (hg t ht).1⟩,fun t ht => (hg t ht).2⟩
  choose g hg using hu
  exact ⟨g,h,fun I => (hg I).1,fun I => (hg I).2⟩

namespace Curve
variable {g : Word → ℝ → Velocity → ℝ}

theorem cont (h : Curve hn F g) (I : Word) (ht : 0 ≤ t) : Continuous (g I t) := by
  obtain ⟨_,hk⟩ := h.lip I
  exact (hk t ht).continuous

theorem first (h : Curve hn F g) (I : Word) (ht : 0 ≤ t) :
    First hn t (joint I F) (g I t) := by
  obtain ⟨X,hX,he⟩ := h.repr I t ht
  exact ⟨ht,X,hX.signed,he⟩

theorem remainder (h : Curve hn F g) (I : Word) :
    ∃ K : ℝ≥0, ∀ t, 0 ≤ t → ∀ w, ‖w‖ ≤ 1 → ∀ v, |g I t (v+w) - g I t v -
      linear (fun i => g (i :: I) t v) w| ≤ K * ‖w‖^2 := by
  obtain ⟨K,hK⟩ := (h.init.derivative I).remainders hn
  refine ⟨K,?_⟩
  intro t ht w hw
  obtain ⟨X,hX,hx⟩ := h.repr I t ht
  choose Y hy using (fun i => h.repr (i :: I) t ht)
  have hY (i) : Response t (joint [i] (joint I F)) (Y i) := by
    rw [← joint_append]
    exact (hy i).1
  have hs : ∀ᵐ v ∂volume, g I t (v+w) = oneVelocity hn X (v+w) :=
    (measurePreserving_add_right volume w).quasiMeasurePreserving.ae hx
  have hc : Continuous (fun v => linear (fun i => g (i :: I) t v) w) := by
    simp only [linear_apply]
    exact continuous_finset_sum _ fun i _ => continuous_const.mul (h.cont _ ht)
  refine everywhere_le ((((h.cont I ht).comp (continuous_id.add continuous_const)).sub
    (h.cont I ht)).sub hc |>.abs) continuous_const ?_
  filter_upwards [hs,hx,ae_all_iff.mpr (fun i => (hy i).2),hK t ht X hX Y hY w hw]
    with v hv hv' hi hr
  rwa [hv,hv',funext hi]

theorem derivative (h : Curve hn F g) (I : Word) (ht : 0 ≤ t) (v : Velocity) :
    HasFDerivAt (g I t) (linear (fun i => g (i :: I) t v)) v := by
  obtain ⟨K,hK⟩ := h.remainder I
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have h₁ : ∀ᶠ w : Velocity in 𝓝 0, ‖w‖ < 1 :=
    (continuous_norm.tendsto (0 : Velocity)).eventually
      (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ w : Velocity in 𝓝 0, (K:ℝ) * ‖w‖ < ε :=
    ((continuous_const.mul continuous_norm).tendsto (0 : Velocity)).eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [h₁,h₂] with w hw hw'
  rw [Real.norm_eq_abs]
  refine (hK t ht w hw.le v).trans ?_
  rw [sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw'.le (norm_nonneg _)

end Curve
end FengWangKac.Sharp.Common
