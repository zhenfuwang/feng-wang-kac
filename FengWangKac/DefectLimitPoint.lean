import FengWangKac.FisherPairBasic
import FengWangKac.FluxRewriteMean

/-! # Stability of the directed defect off the collision diagonal -/

noncomputable section
open MeasureTheory Real Filter Finset
open scoped Topology InnerProductSpace

namespace FengWangKac.DefectLimit

variable {f : Velocity → ℝ} {g : ℕ → Velocity → ℝ}
  {v w : Velocity} {G H G' H' : ℝ}

theorem kernel_smooth (hz : v ≠ 0) (p : Velocity) :
    ContDiffAt ℝ 1 (Function.uncurry coulomb) (v,p) := by
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have h₁ : ContDiffAt ℝ 1 (@Prod.fst Velocity Velocity) (v,p) := contDiffAt_fst
  have h₂ : ContDiffAt ℝ 1 (@Prod.snd Velocity Velocity) (v,p) := contDiffAt_snd
  have hn := h₁.norm ℝ hz
  exact (hn.inv h).smul (h₂.sub (((h₁.inner ℝ h₂).div (hn.pow 2) (pow_ne_zero _ h)).smul h₁))

theorem derivative (h : FluxBounds f G H) (he : v ≠ w) (z : Velocity) :
    fderiv ℝ (fun x => collisionFlux f x w) v z =
      fderiv ℝ (Function.uncurry coulomb) (v-w,logGradient f v - logGradient f w)
        (z,logHessian f v z) := by
  let T (x : Velocity) := (x-w,logGradient f x - logGradient f w)
  have ht : HasFDerivAt T ((ContinuousLinearMap.id ℝ Velocity).prod (logHessian f v)) v :=
    ((hasFDerivAt_id v).sub_const w).prodMk ((h.diff v).hasFDerivAt.sub_const (logGradient f w))
  have hk := (kernel_smooth (sub_ne_zero.mpr he) (T v).2).differentiableAt le_rfl
  exact DFunLike.congr_fun (hk.hasFDerivAt.comp v ht).fderiv z

private theorem apply_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : ℕ → E →L[ℝ] Velocity} {T : E →L[ℝ] Velocity} {x : ℕ → E} {z : E}
    (hd : Tendsto D atTop (𝓝 T)) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => D n (x n)) atTop (𝓝 (T z)) := by
  have hc : Continuous (fun p : (E →L[ℝ] Velocity) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (hd.prodMk_nhds hx)

theorem kernel_tendsto (z : Velocity) (he : v ≠ w)
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x))) :
    let T (u : Velocity → ℝ) := (v-w,logGradient u v - logGradient u w)
    Tendsto (fun n => fderiv ℝ (Function.uncurry coulomb) (T (g n)) (z,logHessian (g n) v z))
      atTop (𝓝 (fderiv ℝ (Function.uncurry coulomb) (T f) (z,logHessian f v z))) := by
  intro T
  have h : Tendsto (fun n => T (g n)) atTop (𝓝 (T f)) :=
    tendsto_const_nhds.prodMk_nhds ((h₁ v).sub (h₁ w))
  have hc := kernel_smooth (sub_ne_zero.mpr he) (logGradient f v - logGradient f w)
  have hd : ContinuousAt (fderiv ℝ (Function.uncurry coulomb)) (T f) :=
    (hc.fderiv_right (m := 0) (by simp)).continuousAt
  have hz : Tendsto (fun n => logHessian (g n) v z) atTop (𝓝 (logHessian f v z)) :=
    apply_limit (h₂ v) tendsto_const_nhds
  exact apply_limit (hd.tendsto.comp h) (tendsto_const_nhds.prodMk_nhds hz)

private theorem trace_limit {L : ℕ → Velocity →L[ℝ] Velocity} {S : Velocity →L[ℝ] Velocity}
    (h : ∀ z, Tendsto (fun n => L n z) atTop (𝓝 (S z))) :
    Tendsto (fun n => FisherPair.trace (L n)) atTop (𝓝 (FisherPair.trace S)) := by
  change Tendsto (fun n => ∑ i : Fin 3, L n (EuclideanSpace.single i 1) i) atTop
    (𝓝 (∑ i : Fin 3, S (EuclideanSpace.single i 1) i))
  refine tendsto_finset_sum _ fun i _ => ?_
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.tendsto.comp
    (h (EuclideanSpace.single i 1))

theorem divergence (hf : FluxBounds f G H) (hg : ∀ n, FluxBounds (g n) G' H')
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x)))
    (he : v ≠ w) :
    Tendsto (fun n => velocityDivergence (fun x => collisionFlux (g n) x w) v) atTop
      (𝓝 (velocityDivergence (fun x => collisionFlux f x w) v)) := by
  let D (u : Velocity → ℝ) := fderiv ℝ (fun x => collisionFlux u x w) v
  have hz (z : Velocity) : Tendsto (fun n => D (g n) z) atTop (𝓝 (D f z)) := by
    unfold D
    rw [derivative hf he]
    exact (kernel_tendsto z he h₁ h₂).congr' (Eventually.of_forall fun n =>
      (derivative (hg n) he z).symm)
  have hs := trace_limit hz
  have heq (n) : velocityDivergence (fun x => collisionFlux (g n) x w) v =
      FisherPair.trace (D (g n)) := FisherPair.divergence_trace ((hg n).differentiableAt_flux he)
  rw [funext heq,FisherPair.divergence_trace (hf.differentiableAt_flux he)]
  exact hs

theorem directed (hf : FluxBounds f G H) (hg : ∀ n, FluxBounds (g n) G' H')
    (h₁ : ∀ x, Tendsto (fun n => logGradient (g n) x) atTop (𝓝 (logGradient f x)))
    (h₂ : ∀ x, Tendsto (fun n => logHessian (g n) x) atTop (𝓝 (logHessian f x)))
    (he : v ≠ w) :
    Tendsto (fun n => directedDefect (g n) v w) atTop (𝓝 (directedDefect f v w)) := by
  let T (u : Velocity → ℝ) := (v-w,logGradient u v - logGradient u w)
  have h : Tendsto (fun n => T (g n)) atTop (𝓝 (T f)) :=
    tendsto_const_nhds.prodMk_nhds ((h₁ v).sub (h₁ w))
  have hc := kernel_smooth (sub_ne_zero.mpr he) (logGradient f v - logGradient f w)
  have ht : Tendsto (fun n => collisionFlux (g n) v w) atTop (𝓝 (collisionFlux f v w)) :=
    by
      change Tendsto ((Function.uncurry coulomb) ∘ fun n => T (g n)) atTop
        (𝓝 (Function.uncurry coulomb (T f)))
      exact hc.continuousAt.tendsto.comp h
  have hi : Tendsto (fun n => ⟪collisionFlux (g n) v w,logGradient (g n) v⟫_ℝ)
      atTop (𝓝 ⟪collisionFlux f v w, logGradient f v⟫_ℝ) := ht.inner (h₁ v)
  unfold directedDefect
  exact (divergence hf hg h₁ h₂ he).add hi

end FengWangKac.DefectLimit
