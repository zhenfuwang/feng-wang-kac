import FengWangKac.BoltzmannSmearDerivatives

/-! # Local Taylor estimates with a slightly wider Gaussian envelope -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}

open Metric

def localInflation (a c : ℝ) := exp (c+c^2/(a-c))

theorem localInflation_one (hc : 0 < c) (hca : c < a) : 1 ≤ localInflation a c :=
  one_le_exp_iff.mpr (add_nonneg hc.le (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hca.le)))

theorem local_bell (hC : 0 ≤ C) (hc : 0 < c) (hca : c < a)
    (hw : w ∈ closedBall v 1) :
    bell C a w ≤ bell (C*localInflation a c) c v := by
  have he : ‖v‖ ≤ ‖w‖+1 := by
    apply (norm_le_norm_add_norm_sub w v).trans
    rw [← dist_eq_norm]
    exact add_le_add le_rfl (mem_closedBall.mp hw)
  have hf := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2) hc.le
  rw [bell,bell,localInflation,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC
  have hg : 2*c*‖w‖ - (a-c)*‖w‖^2 ≤ c^2/(a-c) := by
    rw [le_div_iff₀ (sub_pos.mpr hca)]
    nlinarith only [sq_nonneg ((a-c)*‖w‖ - c)]
  linarith only [hf,hg]

structure LocalTaylor (f : Velocity → ℝ) (v : Velocity) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  value : |f v| ≤ C
  increment : ∀ z, ‖z‖ ≤ 1 → |f (v+z)-f v| ≤ C*‖z‖
  tangent : ∀ z, |fderiv ℝ f v z| ≤ C*‖z‖
  remainder : ∀ z, ‖z‖ ≤ 1 → |f (v+z)-f v-fderiv ℝ f v z| ≤ C*‖z‖^2

theorem GaussianC2.local_taylor (hf : GaussianC2 f C a) (hc : 0 < c) (hca : c < a)
    (v : Velocity) : LocalTaylor f v (bell (C*localInflation a c) c v) := by
  let D := bell (C*localInflation a c) c v
  have he : ∀ w ∈ closedBall v 1, bell C a w ≤ D :=
    fun _ hw => local_bell hf.nonneg hc hca hw
  have hd := hf.smooth.differentiable (by norm_num)
  have hd' := (hf.smooth.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hv := mem_closedBall_self (x := v) zero_le_one
  have hv' := (hf.first v).trans (he v hv)
  have hD := (norm_nonneg _).trans hv'
  refine ⟨hD,?_,?_,?_,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hf.value v).trans (he v hv)
  · intro z hz
    have h := (convex_closedBall v (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hd w) (fun w hw => (hf.first w).trans (he w hw)) hv
      (by simpa [mem_closedBall,dist_eq_norm] using hz : v+z ∈ closedBall v 1)
    rwa [add_sub_cancel_left,Real.norm_eq_abs] at h
  · intro z
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ f v).le_opNorm z).trans (mul_le_mul_of_nonneg_right hv' (norm_nonneg _))
  intro z hz
  have hb (w : Velocity) (hw : w ∈ closedBall v ‖z‖) :
      ‖fderiv ℝ f w - fderiv ℝ f v‖ ≤ D * ‖z‖ := by
    have hh := (convex_closedBall v (1:ℝ)).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hd' u) (fun u hu => (hf.second u).trans (he u hu)) hv
      (closedBall_subset_closedBall hz hw)
    rw [← dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) hD)
  have hr := (convex_closedBall v ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w _ => hd w) hb (mem_closedBall_self (norm_nonneg _))
    (by simp [mem_closedBall,dist_eq_norm] : v+z ∈ closedBall v ‖z‖)
  rwa [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← sq] at hr

end FengWangKac.Boltzmann
