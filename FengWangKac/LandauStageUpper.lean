import FengWangKac.LandauStageBarrier

/-! # Gaussian tails throughout the extracted lifetime -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

open MomentGrowth

theorem Run.diffusion (W : Run Z S) (t : ℝ) (ht : 0 < t) (v p : Velocity) :
    frameQuadratic (W.σ t v) p ≤ (Z.K*cost+1) * ‖p‖ ^ 2 := by
  obtain ⟨s,_,hs⟩ := W.values t ht.le
  rw [W.flow.factor t ht,hs]
  refine ((le_abs_self _).trans ((Z.bounded s).bilinear (Z.slice s) v p p)).trans ?_
  nlinarith only [sq_nonneg ‖p‖]

theorem upper (Z : Extraction a B T f) :
    ∃ A > 0, ∃ α > 0, ∀ t ∈ Ico 0 Z.τ, ∀ v, Z.u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  let C := Z.K*cost+1
  have hK := Z.uniform.size
  have hB := Z.family.size_pos
  have hC : 0 < C := add_pos_of_nonneg_of_pos (mul_nonneg hK.le cost_nonneg) one_pos
  have hL := a.gaussian_pos
  refine ⟨exp (decay B C * T) * a.L₀,by positivity,beta a.L₀ C T,
    beta_pos hL hC Z.family.time.le,?_⟩
  intro t ht v
  obtain ⟨S,hS,he⟩ := exists_between ht.2
  obtain ⟨W⟩ := restrict Z (ht.1.trans_lt hS) he
  rw [← W.agree t hS.le]
  refine (W.flow.widening_bound_until hB hL hC (fun r hr _ => W.ceiling r hr)
    W.density.gaussian (fun r hr _ => W.diffusion r hr) t ht.1 hS.le v).trans ?_
  rw [mul_assoc]
  have htt := ht.2.le.trans Z.horizon.2
  have hβ : beta a.L₀ C T ≤ beta a.L₀ C t :=
    inv_anti₀ (add_pos_of_pos_of_nonneg hL (mul_nonneg (by positivity) ht.1))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left htt (by positivity)))
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left htt
    (by unfold decay; positivity))) ?_ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hβ) (sq_nonneg _))) hL.le

theorem Run.upper (W : Run Z S) :
    ∃ A > 0, ∃ α > 0, ∀ t, 0 ≤ t → ∀ v, W.u t v ≤ A * exp (-α * ‖v‖ ^ 2) := by
  obtain ⟨A,hA,α,hα,h⟩ := Stage.upper Z
  refine ⟨A,hA,α,hα,fun t ht => ?_⟩
  obtain ⟨s,hs,he⟩ := W.values t ht
  rw [he]
  exact h s hs

end Stage

end Landau

end FengWangKac
