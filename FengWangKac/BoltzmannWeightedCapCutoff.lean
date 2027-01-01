import FengWangKac.BoltzmannWeightedCapMass

/-! # A translated cutoff for local Hardy inequalities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α : ℝ}
namespace Polynomial
open PowerWeight.Retained
variable (j₀ : ℕ)

open Clipped

structure Cutoff (g : Velocity → ℝ) (x : Velocity) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  regular : Differentiable ℝ g
  range : ∀ v, g v ∈ Icc 0 1
  inner : ∀ v ∈ closedBall x 1, g v = 1
  outer : ∀ v ∉ closedBall x 2, g v = 0
  slope : ∀ v, ‖fderiv ℝ g v‖ ≤ K

theorem cutoff_exists : ∃ K ≥ (0:ℝ), ∀ x, ∃ g, Cutoff g x K := by
  let u : ContDiffBump (0:Velocity) := ⟨1,2,by norm_num,by norm_num⟩
  obtain ⟨K,hK⟩ := Boltzmann.test_bound u.contDiff u.hasCompactSupport
  refine ⟨K,hK.nonneg,fun x => ⟨fun v => u (v-x),hK.nonneg,?_,fun v =>
    ⟨u.nonneg,u.le_one⟩,?_,?_,?_⟩⟩
  · exact (hK.smooth.differentiable (by norm_num)).comp (differentiable_id.sub_const x)
  · intro v hv
    exact u.one_of_mem_closedBall (by
      rw [mem_closedBall,dist_zero_right]
      rw [mem_closedBall,dist_eq_norm] at hv
      exact hv)
  · intro v hv
    rw [mem_closedBall,dist_eq_norm] at hv
    exact u.zero_of_le_dist (by rw [dist_zero_right]; exact (lt_of_not_ge hv).le)
  intro v
  have he : HasFDerivAt (fun z => u (z-x)) (fderiv ℝ u (v-x)) v :=
    ((hK.smooth.differentiable (by norm_num) _).hasFDerivAt).comp v
      ((hasFDerivAt_id v).sub_const x)
  rw [he.fderiv]
  exact hK.first _

theorem Cutoff.zero_inner (hg : Cutoff g x K) (hv : dist v x < 1) :
    fderiv ℝ g v = 0 := by
  have h : g =ᶠ[𝓝 v] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (show v ∈ ball x 1 from hv)] with w hw
    exact hg.inner _ (ball_subset_closedBall hw)
  rw [h.fderiv_eq]
  simp

theorem Cutoff.zero_outer (hg : Cutoff g x K) (hv : v ∉ closedBall x 2) :
    fderiv ℝ g v = 0 := by
  have h : g =ᶠ[𝓝 v] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
      (show v ∈ (closedBall x 2)ᶜ from hv)] with w hw
    exact hg.outer _ hw
  rw [h.fderiv_eq]
  simp

theorem Cutoff.field (hg : Cutoff g x K) {ψ : Velocity → ℝ} (hψ : Field ψ M) :
    Field (g*ψ) (M+K*M) := by
  have hm := hψ.nonneg
  have hk := hg.nonneg
  refine ⟨by positivity,hg.regular.continuous.mul hψ.cont,fun v => ?_,fun v z hz => ?_⟩
  · rw [Pi.mul_apply,abs_mul,abs_of_nonneg (hg.range v).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg.range v).2).trans
      ((hψ.size v).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity)))
  have hj : |g (v+z)-g v| ≤ K*‖z‖ := by
    rw [← Real.norm_eq_abs]
    simpa only [add_sub_cancel_left] using
      (convex_univ : Convex ℝ (univ : Set Velocity)).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hg.regular y) (fun y _ => hg.slope y) (mem_univ v) (mem_univ (v+z))
  simp only [Pi.mul_apply]
  rw [show g (v+z)*ψ (v+z)-g v*ψ v =
    g (v+z)*(ψ (v+z)-ψ v)+(g (v+z)-g v)*ψ v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hg.range (v+z)).1]
  exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
    (hg.range _).2).trans (hψ.step v z hz)) (mul_le_mul hj (hψ.size v)
    (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Polynomial
end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann
