import FengWangKac.LandauPiece

/-! # Uniform Coulomb integral bounds for signed polynomially decaying data -/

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

def Bounded (f : Velocity → ℝ) (K : ℝ) := ∀ v, |f v| ≤ K * weight 2 v

theorem Bounded.nonneg (hf : Bounded f K) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (weight_pos _ _)

theorem Bounded.cap (hf : Bounded f K) (v : Velocity) : |f v| ≤ K :=
  (hf v).trans (mul_le_of_le_one_right hf.nonneg (weight_one _ _))

theorem Bounded.integrable (hf : Bounded f K) (hc : Continuous f) : Integrable f :=
  ((weight_int (by decide : 2 ≤ 2)).const_mul K).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hf v))

def envelope (v w : Velocity) := weight 2 w + fluxSingularity (v-w)

def cost := (∫ z, weight 2 z) + ∫ z, fluxSingularity z

theorem envelope_nonneg (v w : Velocity) : 0 ≤ envelope v w :=
  add_nonneg (weight_pos _ _).le (indicator_nonneg (fun _ _ => by positivity) _)

theorem envelope_int (v : Velocity) : Integrable (envelope v) :=
  (weight_int (by decide : 2 ≤ 2)).add
    ((integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1))

theorem envelope_mass (v : Velocity) : (∫ w, envelope v w) = cost := by
  unfold envelope cost
  rw [integral_add (weight_int le_rfl)
    ((integrable_comp_sub_left fluxSingularity v).mpr (integrable_inverse_square_ball 1)),
    integral_sub_left_eq_self]

theorem cost_nonneg : 0 ≤ cost := by
  rw [← envelope_mass 0]
  exact integral_nonneg (envelope_nonneg _)

theorem inv_bounds (v w : Velocity) (hne : v ≠ w) :
    weight 2 w / ‖v-w‖ ≤ envelope v w ∧ weight 2 w / ‖v-w‖^2 ≤ envelope v w := by
  have hp := (weight_pos 2 w).le
  have hd := norm_sub_pos_iff.mpr hne
  rcases le_total ‖v-w‖ 1 with h|h
  · have hh : weight 2 w / ‖v-w‖^2 ≤ envelope v w := by
      have hz : v-w ∈ closedBall (0 : Velocity) 1 := by simpa using h
      rw [envelope,fluxSingularity,indicator_of_mem hz]
      exact le_add_of_nonneg_of_le hp ((div_le_div_of_nonneg_right
        (weight_one _ _) (sq_nonneg _)).trans_eq (one_div _))
    exact ⟨(div_le_div_of_nonneg_left hp (sq_pos_of_pos hd)
      (by rw [sq]; exact mul_le_of_le_one_right hd.le h)).trans hh,hh⟩
  have hh : weight 2 w ≤ envelope v w :=
    le_add_of_nonneg_right (indicator_nonneg (fun _ _ => by positivity) _)
  exact ⟨(div_le_self hp h).trans hh,(div_le_self hp (one_le_pow₀ h)).trans hh⟩

theorem Bounded.kernel (hf : Bounded f K) (v p q : Velocity) :
    ∀ᵐ w ∂volume, ‖⟪p,coulomb (v-w) q⟫_ℝ * f w‖ ≤
      ‖p‖*‖q‖*K * envelope v w := by
  filter_upwards [ae_velocity_ne v] with w hw
  have hh := hf.nonneg
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (mul_le_mul ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_coulomb_le _ _) (norm_nonneg _))) (hf w)
    (abs_nonneg _) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (inv_bounds v w hw).1 (by positivity : 0 ≤ ‖p‖*‖q‖*K)
    using 1
  ring

end Landau

end FengWangKac
