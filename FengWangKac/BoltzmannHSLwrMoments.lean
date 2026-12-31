import FengWangKac.BoltzmannHSLwrConserved

/-! # Momentum and kinetic energy are conserved in every hierarchy limit -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

theorem Limit.test_weight2 (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (ht : 0 ≤ t)
    (hh : Measurable H) (hm : ∀ V, ‖H V‖ ≤ K * weight2 V) :
    Integrable (fun V => H V * U n t V) ∧ Tendsto (fun j => expect (block Z n (φ j) t) H)
      atTop (𝓝 (expect (U n t) H)) := by
  have he := hu.fourth_block hz h n ht
  have hf := hu.law hz n ht
  refine ⟨weighted_test_int hf he.integrable hh hm,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hv := (hu.weighted_point hz h n ht).const_mul K
  rw [mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [large hu.strict n] with j hj
  have hk := Nat.le_of_succ_le hj.2
  rw [Real.dist_eq]
  exact weighted_compare (hz.member hj.1 hk ht) hf (hz.fourth_block h hj.1 hk ht) he hh hm

theorem Limit.additive (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (ht : 0 ≤ t)
    {S : Velocity → ℝ} {A₁ : Velocity × ℝ → ℝ}
    (i : Fin k) (hs : Measurable S) (hK : 0 ≤ K)
    (hp : ∀ v, ‖S v‖ ≤ K * (1+‖v‖^2)) (hi : Integrable (fun v => S v * f₀ v))
    (ha : Measurable A₁) (he : ∀ n (V : Configuration n), (∑ j, S (V j)) = A₁ (momentumEnergy V)) :
    Integrable (fun V => S (V i) * U k t V) ∧ (∫ V, S (V i) * U k t V) = ∫ v, S v * f₀ v := by
  obtain ⟨hi',ht'⟩ := hu.test_weight2 hz h ht (hs.comp (measurable_pi_apply i))
    (fun V => (hp _).trans (mul_le_mul_of_nonneg_left (coord_weight2 i V) hK))
  refine ⟨hi',tendsto_nhds_unique_of_eventuallyEq ht' tendsto_const_nhds ?_⟩
  filter_upwards [large hu.strict k] with j hj
  exact hz.block_additive h hj.1 (Nat.le_of_succ_le hj.2) ht i hs hK hp hi ha he

theorem Limit.energy (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (hf : TwoGaussians f₀ c C₀ a A₀) (ht : 0 ≤ t) (i : Fin k) :
    Integrable (fun V => ‖V i‖^2 * U k t V) ∧
      (∫ V, ‖V i‖^2 * U k t V) = ∫ v, ‖v‖^2 * f₀ v := by
  exact hu.additive hz (fourth_int hz.density hf) ht i (measurable_id.norm.pow_const 2)
    zero_le_one (fun v => by simp [Real.norm_of_nonneg (sq_nonneg _)])
    (LongTime.energy_int hz.density hf) measurable_snd (fun _ _ => rfl)

theorem Limit.momentum (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (hf : TwoGaussians f₀ c C₀ a A₀) (ht : 0 ≤ t) (i : Fin k) (v : Velocity) :
    Integrable (fun V => ⟪V i,v⟫_ℝ * U k t V) ∧
      (∫ V, ⟪V i,v⟫_ℝ * U k t V) = ∫ w, ⟪w,v⟫_ℝ * f₀ w := by
  refine hu.additive hz (fourth_int hz.density hf) ht (S := fun w => ⟪w,v⟫_ℝ)
    (A₁ := fun x => ⟪x.1,v⟫_ℝ) i (by fun_prop) (norm_nonneg v) ?_
    (LongTime.momentum_int hz.density hf v) (by fun_prop) ?_
  · intro w
    rw [Real.norm_eq_abs,mul_comm ‖v‖]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (‖w‖-1)]) (norm_nonneg _))
  intro n V
  simp [momentumEnergy,sum_inner]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
