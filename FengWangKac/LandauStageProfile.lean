import FengWangKac.LandauStageMass

/-! # Normalized Gaussian envelopes without any global existence hypothesis -/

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

namespace Run
variable (W : Run Z S)

theorem lower :
    ∃ d > 0, ∃ A > 0, ∀ t, 0 ≤ t → ∀ v, d * exp (-A * ‖v‖ ^ 2) ≤ W.u t v := by
  have hd := lowerMass_pos a
  have ha := a.gradient_pos
  refine ⟨lowerMass a * exp (-(dampingRate (4*a.L₁) Z.L)*T),by positivity,
    4*a.L₁,by positivity,fun t ht => ?_⟩
  obtain ⟨s,hs,he⟩ := W.values t ht
  rw [he]
  exact Z.lower (Ico_subset_Icc_self hs)

theorem profile :
    ∃ c > 0, ∃ L > 0, ∀ t, 0 ≤ t → GaussianProfile c L (W.u t) := by
  obtain ⟨d,hd,A,_,hlo⟩ := W.lower
  obtain ⟨K,hK,α,hα,hup⟩ := W.upper
  have hl := lt_min hα hd
  have hL := hK.trans_le (le_max_left K A)
  refine ⟨_,hl,_,hL,fun t ht => ⟨⟨W.flow.pos t ht,W.mass t ht⟩,?_,?_⟩⟩
  · refine ae_of_all _ fun v => le_trans ?_ (hlo t ht v)
    exact mul_le_mul (min_le_right _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (le_max_right _ _)) (sq_nonneg _)))
      (exp_pos _).le hd.le
  · refine ae_of_all _ fun v => (hup t ht v).trans ?_
    exact mul_le_mul (le_max_left _ _) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _)))
      (exp_pos _).le hL.le

end Run

end Stage

end Landau

end FengWangKac
