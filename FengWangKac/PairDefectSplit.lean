import FengWangKac.PairDefectAverage

/-!
# The truncated pair divergences in Definition 4.3

The differential expression is the divergence in the first velocity
minus the divergence in the second velocity. Antisymmetry writes this
as the sum of the two directed defects. We also identify the divergence
of the flux weighted by the product density off the collision diagonal.
-/

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace

namespace FengWangKac

open PairDefect

def smallPairDefect (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :=
  directed f (smallFlux f R) v w + directed f (smallFlux f R) w v

def largePairDefect (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :=
  directed f (largeFlux f R) v w + directed f (largeFlux f R) w v

def pairFluxDivergence (T : Velocity → Velocity → Velocity) (v w : Velocity) :=
  velocityDivergence (fun x => T x w) v - velocityDivergence (T v) w

variable {f : Velocity → ℝ} {G H : ℝ} {v w : Velocity}

private theorem pairFluxDivergence_add {T : Velocity → Velocity → Velocity}
    (hT : ∀ v w, T w v = -T v w) (v w : Velocity) :
    pairFluxDivergence T v w = velocityDivergence (fun x => T x w) v +
      velocityDivergence (fun x => T x v) w := by
  have he : T v = fun x => -T x v := funext fun x => hT x v
  have hn : velocityDivergence (T v) w =
      -velocityDivergence (fun x => T x v) w := by
    rw [he]
    simp [velocityDivergence,gradient,Finset.sum_neg_distrib]
  rw [pairFluxDivergence,hn,sub_neg_eq_add]

private theorem directed_pair {T : Velocity → Velocity → Velocity}
    (hT : ∀ v w, T w v = -T v w) (f : Velocity → ℝ) (v w : Velocity) :
    directed f T v w + directed f T w v =
      pairFluxDivergence T v w + ⟪T v w,logGradient f v - logGradient f w⟫_ℝ := by
  rw [directed,directed,pairFluxDivergence_add hT,hT v w,inner_neg_left,inner_sub_right]
  ring

theorem smallPairDefect_eq (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    smallPairDefect f R v w = pairFluxDivergence (smallFlux f R) v w +
      ⟪smallFlux f R v w,logGradient f v - logGradient f w⟫_ℝ :=
  directed_pair (smallFlux_swap f R) f v w

theorem largePairDefect_eq (f : Velocity → ℝ) (R : ℝ) (v w : Velocity) :
    largePairDefect f R v w = pairFluxDivergence (largeFlux f R) v w +
      ⟪largeFlux f R v w,logGradient f v - logGradient f w⟫_ℝ :=
  directed_pair (largeFlux_swap f R) f v w

private theorem directed_mass {T : Velocity → Velocity → Velocity}
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hT : DifferentiableAt ℝ (fun x => T x w) v) :
    velocityDivergence (fun x => (f x * f w) • T x w) v =
      f v * f w * directed f T v w := by
  rw [velocityDivergence_smul ((hd v).mul_const (f w)) hT,
    gradient_mul_const (hd v),gradient_eq_density_smul_logGradient hd hp,
    real_inner_smul_left,real_inner_smul_left,real_inner_comm,directed]
  ring

theorem PairDefect.divergence {T : Velocity → Velocity → Velocity}
    (hd : Differentiable ℝ f) (hp : ∀ x, 0 < f x)
    (hT : ∀ v w, T w v = -T v w)
    (h₁ : DifferentiableAt ℝ (fun x => T x w) v)
    (h₂ : DifferentiableAt ℝ (fun x => T x v) w) :
    pairFluxDivergence (fun x y => (f x * f y) • T x y) v w =
      f v * f w * (directed f T v w + directed f T w v) := by
  have he (x y : Velocity) : (f y * f x) • T y x = -((f x * f y) • T x y) := by
    rw [hT x y,mul_comm,smul_neg]
  rw [pairFluxDivergence_add (T := fun x y => (f x * f y) • T x y) he,
    directed_mass (T := T) hd hp h₁,directed_mass (T := T) hd hp h₂]
  ring

namespace FluxBounds

theorem smallFlux_diff (h : FluxBounds f G H) (R : ℝ) (he : v ≠ w) :
    DifferentiableAt ℝ (fun x => smallFlux f R x w) v :=
  ((fluxCutoff_diff R v).mul_const _).smul (h.differentiableAt_flux he)

theorem largeFlux_diff (h : FluxBounds f G H) (R : ℝ) (he : v ≠ w) :
    DifferentiableAt ℝ (fun x => largeFlux f R x w) v :=
  (((fluxCutoff_diff R v).mul_const _).const_sub 1).smul (h.differentiableAt_flux he)

theorem pairDefect_divergence (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) (he : v ≠ w) :
    pairFluxDivergence (fun x y => (f x * f y) • collisionFlux f x y) v w =
      f v * f w * pairDefect f v w :=
  PairDefect.divergence hd hp (collisionFlux_swap f)
    (h.differentiableAt_flux he) (h.differentiableAt_flux he.symm)

theorem smallPairDefect_divergence (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) (R : ℝ) (he : v ≠ w) :
    pairFluxDivergence (fun x y => (f x * f y) • smallFlux f R x y) v w =
      f v * f w * smallPairDefect f R v w :=
  PairDefect.divergence hd hp (smallFlux_swap f R)
    (h.smallFlux_diff R he) (h.smallFlux_diff R he.symm)

theorem largePairDefect_divergence (h : FluxBounds f G H) (hd : Differentiable ℝ f)
    (hp : ∀ x, 0 < f x) (R : ℝ) (he : v ≠ w) :
    pairFluxDivergence (fun x y => (f x * f y) • largeFlux f R x y) v w =
      f v * f w * largePairDefect f R v w :=
  PairDefect.divergence hd hp (largeFlux_swap f R)
    (h.largeFlux_diff R he) (h.largeFlux_diff R he.symm)

private theorem directed_split (h : FluxBounds f G H) (R : ℝ) (he : v ≠ w) :
    directedDefect f v w = directed f (smallFlux f R) v w + directed f (largeFlux f R) v w := by
  have hd := h.smallFlux_diff R he
  have hg := h.largeFlux_diff R he
  have heq : (fun x => collisionFlux f x w) =
      fun x => smallFlux f R x w + largeFlux f R x w :=
    funext fun x => collisionFlux_split f R x w
  rw [directedDefect,directed,directed,FisherPair.divergence_trace hd,
    FisherPair.divergence_trace hg,FisherPair.divergence_trace (h.differentiableAt_flux he),
    heq,fderiv_fun_add hd hg,map_add,collisionFlux_split f R v w,inner_add_left]
  ring

theorem pairDefect_split (h : FluxBounds f G H) (R : ℝ) (he : v ≠ w) :
    pairDefect f v w = smallPairDefect f R v w + largePairDefect f R v w := by
  rw [pairDefect,h.directed_split R he,h.directed_split R he.symm,
    smallPairDefect,largePairDefect]
  ring

end FluxBounds
end FengWangKac
