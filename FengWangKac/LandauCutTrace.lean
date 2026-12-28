import FengWangKac.LandauCutDilation

/-! # Trace control at the velocity scale of a comparison point -/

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

theorem Frame.trace_scaled (hS : Frame ε f x S) (he : 0 < ε) (hf : Continuous f)
    (hc : 0 < c) (hb : Bounded (fun y => f (c • y)) K) :
    frameTrace S ≤ c^2 * (3*K*cost) := by
  let g := fun y => damp ε f x (c • y)
  have hg : Bounded g K := by
    intro y
    have h := damping_range he (x-c • y)
    rw [show g y = damping ε (x-c • y) * f (c • y) from rfl,abs_mul,abs_of_nonneg h.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.2).trans (hb y)
  have hd : Continuous g := (damp_continuous he hf x).comp (continuous_const.smul continuous_id)
  rw [frameTrace_eq_sum_basis]
  calc
    _ ≤ ∑ _ : Fin 3, c^2 * (K*cost) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hS.damped,dilation hc]
      have h := hg.bilinear hd (c⁻¹ • x) (basis i) (basis i)
      rw [norm_basis,one_mul,one_mul] at h
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (sq_nonneg _)
    _ = _ := by simp;ring

theorem Frame.trace (hS : Frame ε f x S) (he : 0 < ε) (hf : Continuous f)
    (hb : Bounded f K) : frameTrace S ≤ 3*K*cost := by
  have hh : Bounded (fun y => f ((1:ℝ) • y)) K := by simpa using hb
  simpa using hS.trace_scaled he hf zero_lt_one hh

theorem laplace_weight (n : ℕ) :
    ∃ C > (0:ℝ), ∀ (S : DiffusionFrame) v,
      bracket v^2 * |frameLaplacian S (weight n) v| ≤ C * frameTrace S * weight n v := by
  obtain ⟨M,hm,_⟩ := Cutoff.radial
  have hh := (Cutoff.constant hm).all hm contDiff_const n
  let C := Cutoff.scale M n
  refine ⟨C,zero_lt_one.trans_le (Cutoff.scale_ge_one hm _),?_⟩
  intro S v
  have hv := bracket_pos v
  have h₁ : |bracket v^(2*n) * bracket v^2 * frameLaplacian S (weight n) v| ≤ C * frameTrace S := by
    rw [weight_eq]
    unfold frameLaplacian frameTrace
    rw [Finset.mul_sum,Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
      hh.hessian v (show 0 < (1 : Velocity → ℝ) v from zero_lt_one) (S i))
  rw [abs_mul,abs_of_pos (by positivity : 0 < bracket v^(2*n)*bracket v^2),mul_assoc] at h₁
  rw [weight,← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  exact h₁

end Cut

end Landau

end FengWangKac
