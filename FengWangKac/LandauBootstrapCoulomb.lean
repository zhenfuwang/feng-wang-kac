import FengWangKac.LandauBootstrapDomination

/-! # Spatial derivatives of the singular potential at every order -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Bootstrap

open Cut
variable {U : Set ℝ} {F : ℝ → Velocity → ℝ}

theorem potential_derivative (hf : ContDiff ℝ ∞ f) (hd : Decay 1 2 K f) (p q x : Velocity) :
    HasFDerivAt (potential p q f) (∫ w, ⟪p,coulomb (x-w) q⟫_ℝ • fderiv ℝ f w) x := by
  have hu := hd.bounded le_rfl
  have h := integral_derivative hf hd p q x
  have he : potential p q f = fun y => ∫ w, ⟪p,coulomb (x-w) q⟫_ℝ * f (w+(y-x)) :=
    funext fun y => potential_shift _ _ _ _ _
  rw [he]
  have hi (y) (hy : y ∈ closedBall x 1) := (shifted_bound hu hy).bilinear_int
    (hf.continuous.comp (continuous_id.add continuous_const)) x p q
  have hh := hasFDerivAt_integral_of_dominated_of_fderiv_le (x₀ := x)
    (F := fun y w => ⟪p,coulomb (x-w) q⟫_ℝ * f (w+(y-x)))
    (F' := fun y w => ⟪p,coulomb (x-w) q⟫_ℝ • fderiv ℝ f (w+(y-x))) zero_lt_one
    ((eventually_mem_set.mpr (closedBall_mem_nhds x zero_lt_one)).mono fun y hy =>
      (hi y hy).1) (hi x (mem_closedBall_self zero_le_one)) (by simpa using h.1)
    (dominate hd p q x) (major_int K p q x)
    (ae_of_all _ fun w y _ => translated_derivative (hf.differentiable (by simp)) p q x w y)
  simpa using hh

theorem potential_D (hf : ContDiff ℝ ∞ f) (hd : Decay 1 2 K f) (p q v : Velocity) :
    D v (potential p q f) = potential p q (D v f) := by
  funext x
  rw [D,(potential_derivative hf hd _ _ x).fderiv,
    ContinuousLinearMap.integral_apply (integral_derivative hf hd p q x)]
  rfl

theorem Layer.potential_word (h : Layer 2 U u) (ht : t ∈ U) (p q : Velocity) (I : Word) :
    partialD I (potential p q (u t)) = potential p q (partialD I (u t)) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    obtain ⟨K,_,hk⟩ := (h.tail I).bounds 1
    rw [cons,ih,potential_D ((h.tail I).spatial.regular _ ht) (hk t ht),cons]

end Bootstrap

end Landau

end FengWangKac
