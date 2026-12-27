import FengWangKac.SharpLowerRowError
import FengWangKac.FluxDerivative
import FengWangKac.LogGenerator

/-! # Symmetric weak kernel for a smooth test with a globally Lipschitz gradient -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace
namespace FengWangKac.Sharp.Lower

variable {n k : ℕ} {F G X Y : Configuration n → ℝ} {a B C D M : ℝ}
open Rosenthal Ghost
variable {r : ℕ} {p l L : ℝ} {f : Velocity → ℝ}
open DualFlux
variable {A : Velocity →L[ℝ] Velocity}
variable {d c : ℝ} {P : ℝ → Configuration n → ℝ} {t T : ℝ} {u : ℝ → Velocity → ℝ}
variable {U H : ℝ}
variable {Y₂ Z₂ : Configuration 2 → ℝ} {K : Velocity × Velocity → ℝ}
  {i j : Fin n} {J : ℝ}
variable {b : InitialBounds} {σ : ℝ → Velocity → DiffusionFrame}
open First
variable {H₁ H₂ : Velocity × Velocity → ℝ}
variable {φ ψ : Velocity → ℝ}
variable {v w : Velocity}

/-- The growth bound is needed only for the endpoint expectations. -/
structure Admissible (φ : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  lip : ∃ C ≥ (0:ℝ), ∀ x y, ‖gradient φ x - gradient φ y‖ ≤ C * ‖x-y‖
  growth : ∃ B ≥ (0:ℝ), ∀ v, |φ v| ≤ B * (1 + ‖v‖^2)

def testFlux (φ : Velocity → ℝ) (v w : Velocity) :=
  coulomb (v-w) (gradient φ v - gradient φ w)

def directed (φ : Velocity → ℝ) (z : Velocity × Velocity) :=
  velocityDivergence (fun v => testFlux φ v z.2) z.1

def weakKernel (φ : Velocity → ℝ) (z : Velocity × Velocity) :=
  if z.1 = z.2 then 0 else (directed φ z + directed φ z.swap) / 2

theorem smooth_gradient (hc : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (gradient φ) :=
  (InnerProductSpace.toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hc.fderiv_right (by simp))

theorem testFlux_regular (hc : ContDiff ℝ ∞ φ) (hne : v ≠ w) :
    ContDiffAt ℝ ∞ (Function.uncurry (testFlux φ)) (v,w) := by
  have hz : ContDiffAt ℝ ∞ (fun z : Velocity × Velocity => z.1 - z.2) (v,w) :=
    (contDiff_fst.sub contDiff_snd).contDiffAt
  have hu := (((smooth_gradient hc).comp contDiff_fst).sub
    ((smooth_gradient hc).comp contDiff_snd)).contDiffAt (x := (v,w))
  have hn := hz.norm ℝ (sub_ne_zero.mpr hne)
  have hn₀ := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  exact (hn.inv hn₀).smul (hu.sub (((hz.inner ℝ hu).div (hn.pow 2) (pow_ne_zero _ hn₀)).smul hz))

theorem directed_continuous (hc : ContDiff ℝ ∞ φ) (hne : v ≠ w) :
    ContinuousAt (directed φ) (v,w) := by
  let F (z : Velocity × Velocity) (x : Velocity) := testFlux φ x z.2
  have hF : ContDiffAt ℝ ∞ (Function.uncurry F) ((v,w),v) :=
    (testFlux_regular hc hne).comp ((v,w),v) (g := Function.uncurry (testFlux φ)) (f := fun z : (Velocity × Velocity) × Velocity =>
      (z.2,z.1.2)) (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt
  suffices h : ContDiffAt ℝ ∞ (directed φ) (v,w) from h.continuousAt
  unfold directed velocityDivergence
  refine ContDiffAt.sum fun k _ => ?_
  let q := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
  have hq := q.contDiff.contDiffAt.comp ((v,w),v) hF
  have hd := ContDiffAt.fderiv (f := fun z x => F z x k) (m := ∞)
    hq contDiffAt_fst (by simp)
  exact q.contDiff.contDiffAt.comp (v,w)
    ((InnerProductSpace.toDual ℝ Velocity).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp
      (v,w) hd)

theorem directed_bound (hc : ContDiff ℝ ∞ φ) (hC : 0 ≤ C)
    (hl : ∀ x y, ‖gradient φ x - gradient φ y‖ ≤ C * ‖x-y‖) (hne : v ≠ w) :
    |directed φ (v,w)| ≤ 21 * C * inverse v w := by
  have hd : DifferentiableAt ℝ (fun x => testFlux φ x w) v :=
    ((testFlux_regular hc hne).differentiableAt (by simp)).comp v
      (f := fun x => (x,w)) (differentiableAt_id.prodMk (differentiableAt_const _))
  have hh : ‖fderiv ℝ (fun x => testFlux φ x w) v‖ ≤ 7 * C / ‖v-w‖ := by
    apply norm_fderiv_le_of_lip' ℝ (by positivity)
    filter_upwards with x
    have h₁ := coulomb_difference (q := gradient φ v - gradient φ w)
      (sub_ne_zero.mpr hne) hC (hl x w)
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at h₁
    rw [div_mul_eq_mul_div,le_div_iff₀' (norm_sub_pos_iff.mpr hne)]
    exact h₁.trans (by linarith only [hl x v])
  exact (velocityDivergence_le hd).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by unfold inverse; ring))

end FengWangKac.Sharp.Lower
