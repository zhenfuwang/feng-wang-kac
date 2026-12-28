import FengWangKac.LandauStagePower

/-! # A one-step moment estimate with a threshold-independent coefficient -/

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

open FiniteCeiling WeakTimeMass

def actionCost (a : InitialBounds) (n : ℕ) :=
  (FiniteCeiling.Data.action_estimate (hardy_pos a) n).choose

theorem actionCost_pos (a : InitialBounds) (n : ℕ) : 0 < actionCost a n :=
  (FiniteCeiling.Data.action_estimate (hardy_pos a) n).choose_spec.1

namespace Run
variable (W : Run Z S)

theorem power_step (hm : 0 < M) (h : ∀ s ∈ Icc 0 S, (∫ v, bracket v ^ n * W.u s v) ≤ M)
    (ht : t ∈ Icc 0 S) :
    (∫ v, bracket v ^ (n+1) * W.u t v) ≤
      |∫ v, bracket v ^ (n+1) * f v| + actionCost a n * M * T := by
  let C := actionCost a n
  let J := ∫ v, bracket v ^ (n+1) * f v
  have hC := actionCost_pos a n
  have htT := ht.2.trans (W.interior.le.trans Z.horizon.2)
  rcases ht.1.eq_or_lt with rfl|ht'
  · rw [W.initial]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨d,hd,L,hL,hp⟩ := W.profile
  have hh := (FiniteCeiling.Data.action_estimate (hardy_pos a) n).choose_spec.2
  refine le_of_tendsto (W.power_limit (n+1) ht'.le) (Eventually.of_forall fun k => ?_)
  let φ := test (n+1) (extent k)
  let m := fun s => ∫ v, φ v * W.u s v
  have hφ := test_smooth (n+1) (extent k)
  have hk := test_compact (n+1) (extent_pos k)
  have h₀ : m 0 ≤ |J| := by
    refine le_trans ?_ (le_abs_self J)
    unfold J
    rw [← W.initial]
    exact integral_mono ((hφ.continuous.mul W.density.continuous).integrable_of_hasCompactSupport
      hk.mul_right) (W.power_int _ le_rfl) fun v =>
        mul_le_mul_of_nonneg_right (test_range _ _ _).2 (W.density.nonneg _)
  have hder (s) (hs : s ∈ Ioo 0 t) := W.flow.compact_test (hs.2.le.trans ht.2) hs.1
    ((hp s hs.1.le).fluxWeight hd hL) hφ hk
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m ht' (W.test_continuous _ _)
    (fun r hr => (hder r hr).differentiableAt.differentiableWithinAt)
  have hs' : s ∈ Icc 0 S := ⟨hs.1.le,hs.2.le.trans ht.2⟩
  have hd₁ : deriv m s = ∫ v, W.u s v * action (W.u s) φ (W.σ s) v := (hder s hs).deriv
  have hbound : deriv m s ≤ C*M := by
    rw [hd₁]
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((W.power_int n hs.1.le).const_mul C) ?_).trans ?_
    · filter_upwards with v
      rw [norm_mul,Real.norm_of_nonneg (W.flow.nonneg s hs.1.le v)]
      exact (mul_le_mul_of_nonneg_left (hh _ (extent_ge k) _ (W.data hs') v (W.σ s)
        (W.flow.factor s hs.1 v)) (W.flow.nonneg s hs.1.le v)).trans_eq (by unfold C actionCost; ring)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (h s hs') hC.le
  rw [he,sub_zero,div_le_iff₀ ht'] at hbound
  change m t ≤ |J| + C*M*T
  have hct : C*M*t ≤ C*M*T := mul_le_mul_of_nonneg_left htT (mul_pos hC hm).le
  linarith only [h₀,hbound,hct]

end Run

end Stage

end Landau

end FengWangKac
