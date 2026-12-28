import FengWangKac.LandauBootstrapPotential

/-! # Commuting every available time derivative with the singular convolution -/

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

theorem Rate.coefficient (h : Rate U u b) (ho : IsOpen U)
    (hu : Layer 2 U u) (hb : Layer 2 U b) (p q : Velocity) :
    Rate U (fun t => potential p q (u t)) (fun t => potential p q (b t)) := by
  intro t ht x
  obtain ⟨K,hK,hk⟩ := hu.bounded
  obtain ⟨M,hM,hm⟩ := hb.bounded
  obtain ⟨r,hr,h'⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  have hi (s) (hs : s ∈ U) := (hk s hs).bilinear_int (hu.spatial.regular _ hs).continuous x p q
  have hj : Bounded (fun w => M*weight 2 w) M := fun w =>
    (abs_of_nonneg (mul_pos hM (weight_pos _ _)).le).le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s w => ⟪p,coulomb (x-w) q⟫_ℝ * u s w)
    (F' := fun s w => ⟪p,coulomb (x-w) q⟫_ℝ * b s w) (x₀ := t) hr
    ((ho.eventually_mem ht).mono fun s hs => (hi s hs).1) (hi t ht)
    ((hm t ht).bilinear_int (hb.spatial.regular _ ht).continuous x p q).1
    ?_ ((envelope_int x).const_mul (‖p‖*‖q‖*M))
    (ae_of_all _ fun w s hs => (h s (h' hs) w).const_mul _)).2
  filter_upwards [hj.kernel x p q] with w hw s hs
  rw [norm_mul,Real.norm_of_nonneg (mul_pos hM (weight_pos _ _)).le] at hw
  rw [norm_mul,Real.norm_eq_abs (b s w)]
  exact (mul_le_mul_of_nonneg_left (hm s (h' hs) w) (norm_nonneg _)).trans hw

theorem Tower.coefficient (h : Tower 2 U n u) (ho : IsOpen U) (p q : Velocity) :
    Tower 0 U n (fun t => potential p q (u t)) := by
  induction n generalizing u with
  | zero => exact h.base.coefficient _ _
  | succ n ih =>
    obtain ⟨hu,v,hv,hv'⟩ := h
    exact ⟨hu.coefficient _ _,_,hv.coefficient ho hu hv'.base p q,ih hv'⟩

end Bootstrap

end Landau

end FengWangKac
