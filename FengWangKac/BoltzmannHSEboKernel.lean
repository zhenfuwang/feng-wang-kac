import FengWangKac.BoltzmannHSEboFrozen

/-! # Compact Riesz tolerances and interpolation of the switching width -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
def allowance (M μ : ℝ) := invCost (quota M) 3 μ + (invCost (quota M) 3 μ + 1)

theorem allowance_nn (hM : 0 ≤ M) (hμ : μ < 3) :
    0 ≤ allowance M μ := by
  have hh := invCost_nn (show 0 ≤ quota M by unfold quota; positivity) hμ
  unfold allowance
  positivity

theorem Stock.kernel_expected (hs : Stock f ν₀ X B P M δ) (hx : ‖x‖ ≤ X)
    (hμ : μ ∈ Ioo (0:ℝ) 3) :
    Expected volume (kernel f x μ) (allowance M μ) := by
  have hi := (hs.growth (y := x) (by linarith)).inside hs.basic hs.quota_nn hμ.1 hμ.2
    zero_lt_one
  have hg : BallGrowth f x 1 (quota M) 3 :=
    fun _ hr _ => hs.growth (y := x) (by linarith) _ hr hr.le
  have hj := hg.outside hs.basic hs.quota_nn hμ.1 hμ.2 zero_lt_one le_rfl le_rfl
  have hk : Integrable (kernel f x μ) := by
    have hu := (integrableOn_union.mpr ⟨hi.integrable,hj.integrable⟩)
    simpa only [union_compl_self,integrableOn_univ] using hu
  refine ⟨hk,?_⟩
  rw [← integral_add_compl (measurableSet_closedBall (x := x) (ε := 1)) hk]
  have hh := hi.le
  rw [Real.one_rpow,mul_one] at hh
  exact add_le_add hh hj.le

theorem switch_width (hr : 0 < r) (hd : r ≤ d) (hξ : ξ ≤ 1) (μ : ℝ) :
    r/d * d^(-μ) ≤ r^ξ * d^(-(μ+ξ)) := by
  have hd' := hr.trans_le hd
  have he := Real.rpow_le_rpow_of_exponent_ge (div_pos hr hd') ((div_le_one hd').mpr hd) hξ
  rw [Real.rpow_one] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ d^(-μ))).trans_eq ?_
  rw [Real.div_rpow hr.le hd'.le,neg_add,Real.rpow_add hd',Real.rpow_neg hd'.le ξ]
  ring

theorem kernel_width (hf : Density f) (hr : 0 < r) (hd : r ≤ ‖x-w‖)
    (hξ : ξ ≤ 1) (μ : ℝ) :
    r/‖x-w‖ * kernel f x μ w ≤ r^ξ * kernel f x (μ+ξ) w := by
  rw [kernel,kernel,norm_sub_rev w x,mul_left_comm,mul_left_comm (r^ξ)]
  exact mul_le_mul_of_nonneg_left (switch_width hr hd hξ μ) (hf.nonneg _)

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
