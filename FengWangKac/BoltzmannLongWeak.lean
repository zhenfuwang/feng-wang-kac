import FengWangKac.BoltzmannLongBalance

/-! # Weak formulation for all twice differentiable tests with bounded Hessian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

open Packets

theorem curvature_growth (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B) :
    QuadraticTest ψ (‖ψ 0‖ + ‖fderiv ℝ ψ 0‖ + B) := by
  have hb := hA.nonneg
  refine ⟨hd.continuous.measurable,by positivity,fun v => ?_⟩
  have ht := hA.remainder hd 0 v
  rw [zero_add,← Real.norm_eq_abs] at ht
  have hl := (fderiv ℝ ψ 0).le_opNorm v
  have hv : ‖v‖ ≤ linearEnergy v := by unfold linearEnergy; nlinarith [sq_nonneg (‖v‖-1)]
  have hm := mul_le_mul_of_nonneg_left hv (norm_nonneg (fderiv ℝ ψ 0))
  have hi := mul_le_mul_of_nonneg_left (linearEnergy_one v) (norm_nonneg (ψ 0))
  have hn := mul_le_mul_of_nonneg_left (show ‖v‖^2 ≤ linearEnergy v by
    unfold linearEnergy; linarith) hb
  calc
    ‖ψ v‖ = ‖(ψ v-ψ 0-fderiv ℝ ψ 0 v)+fderiv ℝ ψ 0 v+ψ 0‖ := by
      rw [sub_add_cancel,sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans
      ((add_le_add (norm_add_le _ _) le_rfl).trans (by linarith only [ht,hl,hm,hi,hn]))

theorem cut_formula (he : GoodCut b ε) (hγ : VerySoft γ) (hf : LogSlice f c C a A L)
    (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B) :
    (∫ v, ψ v * Q (cutoff b γ ε) f f v) =
      meanPair (cutVariation b γ ε ψ) (velocityLaw f) (velocityLaw f) := by
  let W := cutoff b γ ε
  obtain ⟨hi,hq⟩ := (curvature_growth hd hA).cut_weak hf he hγ
  have eq : (fun z : Event => product f f (before z) * collisionChange ψ z) =
      fun z => product f f z.1 * W.pair.move (pairSum ψ) z := by
    funext z
    rw [Jump.move,Rate.pair_target]
    simp only [collisionChange,before,after,pairSum,sub_add_eq_sub_sub]
  rw [eq] at hi hq
  have hh := Jump.test_generator (J := W.pair) (g := product f f) (f := pairSum ψ) hi
  refine hq.trans ((congrArg (fun x : ℝ => 1/2 * x) hh.symm).trans ?_)
  refine Eq.trans ?_ (pairReference_integral hf.density (cutVariation b γ ε ψ)).symm
  dsimp only [W]
  simp_rw [cutVariation_generator he hγ hd.continuous,
    mul_left_comm (product f f _) (1/2:ℝ),integral_const_mul]

theorem full_formula (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B) :
    (∫ v, ψ v * softQ b γ f v) =
      meanPair (variation b γ ψ) (velocityLaw f) (velocityLaw f) := by
  have hc := Capped.density (velocityLaw_prob hf.density) hf.bounds.upper_pos.le
    (ae_of_all _ hf.bounds.upper_const)
  refine tendsto_nhds_unique ((curvature_growth hd hA).cut_limit hf hb hγ) ?_
  refine Tendsto.congr' ?_ (cut_mean_limit hb hγ hc hd hA)
  filter_upwards [eventually_good_cut hb] with ε he
  exact (cut_formula he hγ hf hd hA).symm

theorem weak_form (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (ht : t ∈ Icc (0:ℝ) T) (hd : ContDiff ℝ 2 ψ) (hA : Curvature ψ B) :
    WeakTest (fun r => velocityLaw (u r)) t (variation b γ ψ) ψ := by
  obtain ⟨hi,he⟩ := (curvature_growth hd hA).equation hu hb hγ ht
  have hh : (fun r => ∫ v, ψ v * softQ b γ (u r) v) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun r => meanPair (variation b γ ψ) (velocityLaw (u r)) (velocityLaw (u r))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact full_formula (hu.slice r ⟨hr.1.le,hr.2.trans ht.2⟩) hb hγ hd hA
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1] at hi
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr (hi.congr hh),?_⟩
  rw [velocityLaw_integral (hu.slice t ht).density,velocityLaw_integral hu.initial.density,he,
    intervalIntegral.integral_of_le ht.1,intervalIntegral.integral_of_le ht.1,integral_congr_ae hh]

end LongTime

end FengWangKac.Boltzmann
