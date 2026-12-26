import FengWangKac.RotationPairGradient
import FengWangKac.FisherPairBasic

/-!
# Pair divergence in relative coordinates

For an antisymmetric flux the two directed divergences add up to
the divergence in the relative coordinate. Multiplication by the
centered density turns the difference of scores into the gradient
of that density.
-/

noncomputable section
open Real InnerProductSpace
open scoped ContDiff InnerProductSpace

namespace FengWangKac.Rotation.Pair

variable {f : Velocity → ℝ}

theorem flux_diff (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    {v w : Velocity} (hne : v ≠ w) :
    DifferentiableAt ℝ (Function.uncurry (collisionFlux f)) (v,w) := by
  have hd := (score_smooth hf hp).differentiable (by simp)
  have hx : DifferentiableAt ℝ Prod.fst (v,w) := differentiableAt_fst
  have hy : DifferentiableAt ℝ Prod.snd (v,w) := differentiableAt_snd
  have hz := hx.sub hy
  have hq := ((hd v).comp (v,w) hx).sub ((hd w).comp (v,w) hy)
  have hn := hz.norm ℝ (sub_ne_zero.mpr hne)
  have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact (hn.inv hn₀).smul
    (hq.sub (((hz.inner ℝ hq).mul ((hn.fun_pow 2).inv (pow_ne_zero 2 hn₀))).smul hz))

theorem relative_flux {T : Velocity → Velocity → Velocity} {c r : Velocity}
    (hs : ∀ x y, T y x = -T x y)
    (ht : DifferentiableAt ℝ (Function.uncurry T) (c+r,c-r)) :
    DifferentiableAt ℝ (fun z => T (c+z) (c-z)) r ∧
      velocityDivergence (fun z => T (c+z) (c-z)) r =
        velocityDivergence (fun x => T x (c-r)) (c+r) +
        velocityDivergence (fun y => T y (c+r)) (c-r) := by
  let I := ContinuousLinearMap.id ℝ Velocity
  let Z : Velocity →L[ℝ] Velocity := 0
  let L := fderiv ℝ (Function.uncurry T) (c+r,c-r)
  have hi : HasFDerivAt (fun x => (x,c-r)) (I.prod Z) (c+r) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const (c-r) _)
  have hj : HasFDerivAt (fun y => (c+r,y)) (Z.prod I) (c-r) :=
    (hasFDerivAt_const (c+r) _).prodMk (hasFDerivAt_id _)
  have hz : HasFDerivAt (fun z => (c+z,c-z)) (I.prod (-I)) r :=
    ((hasFDerivAt_id r).const_add c).prodMk ((hasFDerivAt_id r).const_sub c)
  have ha : HasFDerivAt (fun x => T x (c-r)) (L.comp (I.prod Z)) (c+r) :=
    ht.hasFDerivAt.comp (c+r) (f := fun x => (x,c-r)) hi
  have hb' : HasFDerivAt (fun y => T (c+r) y) (L.comp (Z.prod I)) (c-r) :=
    ht.hasFDerivAt.comp (c-r) (f := fun y => (c+r,y)) hj
  have hb : HasFDerivAt (fun y => T y (c+r)) (-(L.comp (Z.prod I))) (c-r) := by
    rw [show (fun y => T y (c+r)) = -(fun y => T (c+r) y) from funext fun y => hs (c+r) y]
    exact hb'.neg
  have hx : HasFDerivAt (fun z => T (c+z) (c-z)) (L.comp (I.prod (-I))) r :=
    ht.hasFDerivAt.comp r (f := fun z => (c+z,c-z)) hz
  have he : L.comp (I.prod (-I)) = L.comp (I.prod Z) + -(L.comp (Z.prod I)) := by
    ext v : 1
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.comp_apply]
    rw [← map_neg,← map_add]
    congr 1
    ext <;> simp [I,Z]
  refine ⟨hx.differentiableAt,?_⟩
  rw [FisherPair.divergence_trace hx.differentiableAt,
    FisherPair.divergence_trace ha.differentiableAt,FisherPair.divergence_trace hb.differentiableAt,
    hx.fderiv,ha.fderiv,hb.fderiv,he,map_add]

theorem product_flux (hf : ContDiff ℝ ∞ f) (hp : ∀ v, 0 < f v)
    (c r : Velocity) (hr : r ≠ 0) :
    pairDefect f (c+r) (c-r) * centeredProduct f c r =
      velocityDivergence (fun z => coulomb ((2:ℝ) • z) (gradient (centeredProduct f c) z)) r := by
  have hd (z : Velocity) : c+z - (c-z) = (2:ℝ) • z := by module
  have hne : c+r ≠ c-r := sub_ne_zero.mp ((hd r).symm ▸ smul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hr)
  obtain ⟨hx,hdiv⟩ := relative_flux (collisionFlux_swap f) (flux_diff hf hp hne)
  have he : (fun z => coulomb ((2:ℝ) • z) (gradient (centeredProduct f c) z)) =
      fun z => centeredProduct f c z • collisionFlux f (c+z) (c-z) := by
    funext z
    rw [gradient_centeredProduct hf hp,collisionFlux,hd]
    simp only [coulomb,real_inner_smul_right,div_eq_mul_inv]
    module
  rw [he,velocityDivergence_smul ((centeredProduct_smooth hf c).differentiable (by simp) r) hx,
    gradient_centeredProduct hf hp,real_inner_smul_left,real_inner_comm,hdiv,pairDefect_eq]
  ring

end FengWangKac.Rotation.Pair
