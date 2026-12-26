import FengWangKac.KacFisherPropagationCoordinates

/-!
# Velocity directions and Fisher integrands

The increment of a single velocity, a common pair displacement,
and an opposite pair displacement are linear embeddings of velocity
space into configuration space. The parallelogram identity recovers
the two individual particle costs from the last two displacements.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {i j : Fin N} {F : Configuration N → ℝ}

abbrev Direction (N : ℕ) := Velocity →L[ℝ] Configuration N

def projectGradient (D : Direction N) (F : Configuration N → ℝ) (V : Configuration N) :=
  (toDual ℝ Velocity).symm ((fderiv ℝ F V).comp D)

def cost (D : Direction N) (F : Configuration N → ℝ) (V : Configuration N) :=
  ‖projectGradient D (log ∘ F) V‖ ^ 2 * F V

def totalCost (F : Configuration N → ℝ) (V : Configuration N) :=
  ∑ k, cost (injectionAt k) F V

theorem cost_continuous (D : Direction N) (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) :
    Continuous (cost D F) := by
  have hl : ContDiff ℝ ∞ (log ∘ F) := hf.log fun V => (hp V).ne'
  have hc : Continuous (projectGradient D (log ∘ F)) :=
    (toDual ℝ Velocity).symm.continuous.comp
      ((hl.continuous_fderiv (by simp)).clm_comp continuous_const)
  exact (hc.norm.pow 2).mul hf.continuous

theorem totalCost_continuous (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) :
    Continuous (totalCost F) :=
  continuous_finset_sum _ fun k _ => cost_continuous (injectionAt k) hf hp

theorem cost_particle (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (i : Fin N)
    (V : Configuration N) : cost (injectionAt i) F V =
      ‖particleGradient (log ∘ F) i V‖^2 * F V := by
  have hl : ContDiff ℝ ∞ (log ∘ F) := hf.log fun V => (hp V).ne'
  rw [particleGradient_eq (hl.differentiable (by simp) V)]
  rfl

theorem cost_pair (i j : Fin N) (F : Configuration N → ℝ) (V : Configuration N) :
    cost (parallel i j) F V + cost (spread i j) F V =
      2 * (cost (injectionAt i) F V + cost (injectionAt j) F V) := by
  simp only [cost,projectGradient,parallel,spread,ContinuousLinearMap.comp_add,
    ContinuousLinearMap.comp_sub,map_add,map_sub,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem gradient_restriction {p : Velocity → Configuration N} {D : Direction N} {r : Velocity}
    (hd : HasFDerivAt p D r) (hf : Differentiable ℝ F) :
    gradient (F ∘ p) r = projectGradient D F (p r) := by
  rw [gradient,((hf (p r)).hasFDerivAt.comp r hd).fderiv]
  rfl

theorem fisher_restriction {p : Velocity → Configuration N} {D : Direction N} {r : Velocity}
    (hd : HasFDerivAt p D r) (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) :
    fisher (F ∘ p) r = cost D F (p r) := by
  have hl : ContDiff ℝ ∞ (log ∘ F) := hf.log fun V => (hp V).ne'
  change ‖gradient ((log ∘ F) ∘ p) r‖^2 * F (p r) = _
  rw [gradient_restriction hd (hl.differentiable (by simp))]
  rfl

theorem replacePair_derivative (i j : Fin N) (V : Configuration N) (r : Velocity) :
    HasFDerivAt (replacePair i j V) (spread i j) r :=
  ((spread i j).hasFDerivAt.comp r (f := fun z => z - relative i j V)
    ((hasFDerivAt_id r).sub_const (relative i j V))).const_add V

theorem fisher_slice (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V) (i j : Fin N)
    (V : Configuration N) (r : Velocity) :
    fisher (slice i j F V) r = cost (spread i j) F (replacePair i j V r) :=
  fisher_restriction (replacePair_derivative i j V r) hf hp

def moving (i j : Fin N) (D : Direction N) (F : Configuration N → ℝ)
    (V : Configuration N) (y : Velocity) := slice i j F (V + D y)

theorem moving_smooth (hf : ContDiff ℝ ∞ F) (i j : Fin N) (D : Direction N)
    (V : Configuration N) : ContDiff ℝ ∞ (Function.uncurry (moving i j D F V)) :=
  (slice_smooth hf i j).comp
    ((contDiff_const.add (D.contDiff.comp contDiff_fst)).prodMk contDiff_snd)

theorem external_eq (hf : ContDiff ℝ ∞ F) (hp : ∀ V, 0 < F V)
    {D : Direction N} (hD : ∀ y, relative i j (D y) = 0) (V : Configuration N) (r : Velocity) :
    externalFisher (moving i j D F V) 0 r = cost D F (replacePair i j V r) := by
  let p := fun y => replacePair i j V r + D y
  have hd : HasFDerivAt p D 0 := D.hasFDerivAt.const_add _
  have he : (fun y => moving i j D F V y r) = F ∘ p :=
    funext fun y => congrArg F (replacePair_move i j V (D y) r (hD y))
  rw [externalFisher,he,fisher_restriction hd hf hp,show p 0 = replacePair i j V r by simp [p]]

end FengWangKac.KacFisherPropagation
