import FengWangKac.BoltzmannCollision
import Mathlib.Analysis.Normed.Group.BallSphere

/-! # Incoming directions, scattering cosines and exchange of the two labels -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

def pole : Direction := ⟨EuclideanSpace.single 0 1,by simp⟩

def incoming (p : Pair) : Direction :=
  if h : speed p = 0 then pole else
    ⟨(speed p)⁻¹ • relative p,by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (speed_nonneg _))]
      exact inv_mul_cancel₀ h⟩

def cosine (p : Pair) (σ : Direction) := ⟪(incoming p : Velocity),(σ : Velocity)⟫_ℝ

theorem incoming_eq (h : speed p ≠ 0) :
    (incoming p : Velocity) = (speed p)⁻¹ • relative p := by
  simp [incoming,h]

theorem measurable_incoming : Measurable incoming := by
  have he : (fun p => (incoming p : Velocity)) =
      fun p => if speed p = 0 then (pole : Velocity) else (speed p)⁻¹ • relative p := by
    funext p
    by_cases h : speed p = 0 <;> simp [incoming,h]
  exact Measurable.subtype_mk (f := fun p => (incoming p : Velocity)) (by
    rw [he]
    exact Measurable.ite (measurableSet_eq_fun continuous_speed.measurable measurable_const)
      measurable_const (continuous_speed.measurable.inv.smul continuous_relative.measurable)) (h := fun p => (incoming p).property)

theorem measurable_cosine : Measurable (Function.uncurry cosine) :=
  ((continuous_fst.inner (𝕜 := ℝ) continuous_snd) :
    Continuous (fun q : Pair => ⟪q.1,q.2⟫_ℝ)).measurable.comp
      ((measurable_subtype_coe.comp (measurable_incoming.comp measurable_fst)).prodMk
        (measurable_subtype_coe.comp measurable_snd))

theorem abs_cosine (p : Pair) (σ : Direction) : |cosine p σ| ≤ 1 := by
  simpa only [cosine,unit_norm,mul_one] using
    abs_real_inner_le_norm (incoming p : Velocity) (σ : Velocity)

theorem relative_eq (p : Pair) : speed p • (incoming p : Velocity) = relative p := by
  by_cases h : speed p = 0
  · rw [h,zero_smul,(norm_eq_zero.mp h)]
  rw [incoming_eq h,smul_inv_smul₀ h]

@[simp] theorem outgoing_incoming (p : Pair) : outgoing p (incoming p) = p := by
  rw [outgoing,relative_eq,assemble_pair]

theorem incoming_outgoing (h : speed p ≠ 0) (σ : Direction) :
    incoming (outgoing p σ) = σ := by
  apply Subtype.ext
  rw [incoming_eq (by rwa [speed_outgoing]),speed_outgoing,relative_outgoing,inv_smul_smul₀ h]

@[simp] theorem outgoing_twice (p : Pair) (σ τ : Direction) :
    outgoing (outgoing p σ) τ = outgoing p τ := by
  unfold outgoing
  rw [center_assemble,speed,relative_assemble,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg (speed_nonneg _)]

theorem cosine_reverse (h : speed p ≠ 0) (σ : Direction) :
    cosine (outgoing p σ) (incoming p) = cosine p σ := by
  rw [cosine,cosine,incoming_outgoing h,real_inner_comm]

@[simp] theorem speed_swap (p : Pair) : speed p.swap = speed p := by
  simp only [speed,relative,Prod.fst_swap,Prod.snd_swap,norm_sub_rev p.2 p.1]

@[simp] theorem outgoing_swap (p : Pair) (σ : Direction) :
    outgoing p.swap (-σ) = (outgoing p σ).swap := by
  have he : center p.swap = center p := by simp [center,add_comm]
  have hn : ((-σ : Direction) : Velocity) = -(σ : Velocity) := rfl
  simp only [outgoing,he,speed_swap,hn,smul_neg,assemble,Prod.swap_prod_mk,neg_neg,
    sub_eq_add_neg]

theorem incoming_swap (h : speed p ≠ 0) : incoming p.swap = -incoming p := by
  apply Subtype.ext
  change (incoming p.swap : Velocity) = -(incoming p : Velocity)
  rw [incoming_eq (by rwa [speed_swap]),incoming_eq h,speed_swap]
  simp only [relative,Prod.fst_swap,Prod.snd_swap,← neg_sub p.1 p.2,smul_neg]

theorem cosine_swap (h : speed p ≠ 0) (σ : Direction) :
    cosine p.swap (-σ) = cosine p σ := by
  rw [cosine,cosine,incoming_swap h]
  change ⟪-(incoming p : Velocity),-(σ : Velocity)⟫_ℝ = _
  rw [inner_neg_left,inner_neg_right,neg_neg]

end FengWangKac.Boltzmann
