import FengWangKac.BoltzmannLaplaceSector

/-! # Absolute integrability of the dual Laplace flux -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

def dualFlux (W : Rate) (i j : Fin n) (Ξ : Configuration n) (F : Configuration n → ℝ)
    (z : Configuration n × Direction) :=
  F z.1 * (W (extract i j Ξ,z.2) *
    (laplaceTest (collide i j Ξ z.2) z.1 - laplaceTest Ξ z.1))

theorem laplace_joint : Continuous (fun z : Configuration n × Configuration n =>
    laplaceTest z.1 z.2) := by unfold laplaceTest configDot; fun_prop

theorem dualFlux_meas (W : Rate) (i j : Fin n) (Ξ : Configuration n)
    (hx : Integrable F) :
    AEStronglyMeasurable (dualFlux W i j Ξ F) (volume.prod surface) := by
  have hm : Measurable (fun z : Configuration n × Direction => W (extract i j Ξ,z.2)) :=
    W.measurable.comp (measurable_const.prodMk measurable_snd)
  have hc : Continuous (fun z : Configuration n × Direction =>
      laplaceTest (collide i j Ξ z.2) z.1 - laplaceTest Ξ z.1) :=
    (laplace_joint.comp (((continuous_collide i j).comp
      (continuous_const.prodMk continuous_snd)).prodMk continuous_fst)).sub
        ((continuous_laplaceTest Ξ).comp continuous_fst)
  exact hx.aestronglyMeasurable.comp_fst.mul
    (hm.aestronglyMeasurable.mul hc.aestronglyMeasurable)

theorem SectorLaw.dualFlux_finite (hx : SectorLaw S x) (hs : Sector S R)
    (hw : W.pair.Bounded L) (i j : Fin n) (Ξ : Configuration n) :
    Integrable (dualFlux W i j Ξ x) (volume.prod surface) := by
  let B := exp (n*R^2 + totalKinetic Ξ)
  have hb : Integrable (fun σ => W (extract i j Ξ,σ)) surface :=
    hw.integrable (extract i j Ξ)
  have hu := (hx.integrable.mul_prod hb).mul_const (B+B)
  refine hu.mono' (dualFlux_meas W i j Ξ hx.integrable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx.support,Measure.quasiMeasurePreserving_fst.ae hx.nonneg] with z hz hp
  unfold dualFlux
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg (W.nonneg _)]
  by_cases h : x z.1 = 0
  · simp [h]
  have he : laplaceTest (collide i j Ξ z.2) z.1 ≤ B :=
    (hs.laplace_cap (hz h) _).trans_eq (by rw [totalKinetic_collide])
  have hd := abs_sub (laplaceTest (collide i j Ξ z.2) z.1) (laplaceTest Ξ z.1)
  simp only [laplaceTest,abs_of_pos (exp_pos _)] at hd
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.trans (add_le_add he (hs.laplace_cap (hz h) Ξ)))
    (mul_nonneg hp (W.nonneg _))

end FengWangKac.Boltzmann
