import FengWangKac.LandauCutGaussian

/-! # Propagate an initial Gaussian lower bound with an exterior correction -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def Lower (f : Velocity → ℝ) (R d A : ℝ) :=
  ∀ x, ‖x‖ ≤ R → d*exp (-A*‖x‖^2) ≤ f x

theorem Solution.lower (hu : Solution ε R B T f u τ)
    (hL : 0 < L) (htr : TraceBound ε u τ L) (hd : 0 < d) (hA : 0 < A)
    (hl : Lower f R d A) (hs : s ∈ Icc 0 τ) (v : Velocity) :
    gaussianBarrier d A (dampingRate A L) s v - u s v ≤ d*exp (-A*R^2) := by
  let k := dampingRate A L
  let g := fun t x => gaussianBarrier d A k t x - u t x
  let K := d*exp (-A*R^2)
  have hK : 0 < K := by unfold K;positivity
  have hk : 0 < k := by unfold k dampingRate; positivity
  have hc : Continuous (fun z : ℝ × Velocity => gaussianBarrier d A k z.1 z.2) := by
    unfold gaussianBarrier
    fun_prop
  have hg : ContinuousOn (Function.uncurry g) (Icc 0 τ ×ˢ univ) :=
    hc.continuousOn.sub hu.continuous
  have he (r) (hr : r ∈ Icc 0 τ) (x) (hx : R < ‖x‖) : g r x ≤ K := by
    refine (sub_le_self _ (hu.nonneg hr x)).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hd.le
    exact (sub_le_self _ (mul_nonneg hk.le hr.1)).trans
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hu.radius.le hx.le _) (neg_nonpos.mpr hA.le))
  have hi (x) : g 0 x ≤ K := by
    rcases le_or_gt ‖x‖ R with hh|hh
    · apply le_trans _ hK.le
      simpa only [g,gaussianBarrier,mul_zero,sub_zero,hu.initial,sub_nonpos] using hl x hh
    exact he _ (left_mem_Icc.mpr hu.time.1.le) _ hh
  by_contra! h
  obtain ⟨t,ht,x,_,hm⟩ := cylinder_max hg he hi hs h
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨S,hS⟩ := frame_exists hu.core (hu.data t ht') x
  have hh := slow_contact hu.core (hu.data t ht') hS hL (htr t ht' x S hS)
    hd hA (hm t ht')
  have hj := time_max ht ((gaussianBarrier_time d A k t x).hasDerivWithinAt.sub
    (hu.equation t ht' x)) (fun r hr => hm r hr x)
  exact hh.not_ge (sub_nonneg.mp hj)

end Cut

end Landau

end FengWangKac
