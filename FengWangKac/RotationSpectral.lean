import FengWangKac.RotationSpectralApproximation
import FengWangKac.RotationSpectralBundle

/-!
# Spectral gap six for angular derivatives of even functions

The inverse angular Laplacian on a finite expansion gives a dual
inequality. The error is a weighted square of the difference from
the polynomial, so uniform approximation suffices for passage to
smooth functions even though the conclusion involves two derivatives.
-/

noncomputable section
open MeasureTheory Finset Filter Set
open scoped ContDiff Topology

namespace FengWangKac.Rotation
namespace Spectral

variable {ρ g : Velocity → ℝ}

theorem rotation_even (hg : ContDiff ℝ ∞ g) (he : ∀ x, g (-x) = g x)
    (j : Fin 3) (x : Velocity) : X j g (-x) = X j g x := by
  let N := -(ContinuousLinearMap.id ℝ Velocity)
  have hn : g ∘ N = g := funext he
  have hd := ((hg.differentiable (by simp) (N x)).hasFDerivAt.comp x N.hasFDerivAt).fderiv
  rw [hn] at hd
  have ha := congrArg (fun L : Velocity →L[ℝ] ℝ => L (rot j x)) hd
  simpa only [N,ContinuousLinearMap.neg_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply,X,rot,map_neg] using ha.symm

theorem Modes.dual {s : Finset ℝ} {q : ℝ → Velocity → ℝ} (m : Modes s q)
    (h : Weight ρ) (hg : ContDiff ℝ ∞ g) (j : Fin 3) :
    6 * pair ρ (X j g) (X j g) ≤ energy ρ (X j g) (X j g) +
      6 * pair ρ (fun x => X j g x - total s q x) (fun x => X j g x - total s q x) := by
  have hu := X_smooth j hg
  have hx (i : Fin 3) (_ : i ∈ Finset.univ) :
      0 ≤ pair ρ (X i (X j g)) (X i (X j g)) -
        2 * pair ρ (X i (X j g)) (field s q i) + pair ρ (field s q i) (field s q i) :=
    (nonneg h _).trans_eq (sub_square h (X_smooth i hu).continuous (m.continuous_field i))
  have hz := sum_nonneg hx
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,m.against_rotation h hg j] at hz
  rw [sub_square h hu.continuous m.continuous_total,energy]
  linarith only [hz,m.norm_field h]

theorem small_error {u : Velocity → ℝ} {ε : ℝ} (h : Weight ρ)
    (hc : Continuous u) (hm : ∀ x ∈ tsupport ρ, |u x| ≤ ε) :
    pair ρ u u ≤ ε ^ 2 * ∫ x, ρ x := by
  have hi : Integrable ρ := h.smooth.continuous.integrable_of_hasCompactSupport h.compact
  rw [← integral_const_mul]
  refine integral_mono (integrable h (hc.mul hc)) (hi.const_mul _) fun x => ?_
  dsimp only
  by_cases hz : ρ x = 0
  · simp [hz]
  have hs : x ∈ tsupport ρ := subset_tsupport ρ hz
  rw [mul_comm (ε ^ 2),← sq,← sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hm x hs) 2) (h.nonneg x)

theorem approximate_gap (h : Weight ρ) (hp : ∀ p ∈ coordinateAlgebra, EvenExpansion p)
    (hg : ContDiff ℝ ∞ g) (he : ∀ x, g (-x) = g x) (j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    6 * pair ρ (X j g) (X j g) ≤ energy ρ (X j g) (X j g) + 6 * (ε ^ 2 * ∫ x, ρ x) := by
  have hu := (X_smooth j hg).continuous
  obtain ⟨p,hp',hb⟩ := approx h hu (rotation_even hg he j) hε
  obtain ⟨s,q,hq,ht⟩ := hp p hp'
  have m : Modes s q := ⟨fun a ha => (hq a ha).1,fun a ha => (hq a ha).2.1,
    fun a ha => (hq a ha).2.2⟩
  have hq' : symmPart p = total s q := funext ht
  rw [hq'] at hb
  exact (m.dual h hg j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (small_error h (hu.sub m.continuous_total) hb) (by norm_num)))

end Spectral

open Spectral

theorem Weight.even_gap_of_expansion {ρ : Velocity → ℝ} (h : Weight ρ)
    (hp : ∀ p ∈ coordinateAlgebra, EvenExpansion p) {g : Velocity → ℝ}
    (hg : ContDiff ℝ ∞ g) (he : ∀ x, g (-x) = g x) (j : Fin 3) :
    6 * avg ρ (fun x => (X j g x)^2) ≤ ∑ i, avg ρ (fun x => (X i (X j g) x)^2) := by
  let E := Spectral.energy ρ (X j g) (X j g)
  have heps : Tendsto (fun ε : ℝ => E + 6 * (ε ^ 2 * ∫ x, ρ x)) (𝓝[>] 0) (𝓝 E) := by
    have hc : Continuous (fun ε : ℝ => E + 6 * (ε ^ 2 * ∫ x, ρ x)) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero] using
      (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  simp only [sq]
  change 6 * pair ρ (X j g) (X j g) ≤ E
  apply ge_of_tendsto heps
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact approximate_gap h hp hg he j hε

end FengWangKac.Rotation
