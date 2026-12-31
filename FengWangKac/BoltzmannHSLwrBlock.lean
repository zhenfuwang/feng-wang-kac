import FengWangKac.BoltzmannHSLwrFourth

/-! # Fourth moments of all fixed blocks and their strong limits -/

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

open Sums

theorem Chain.fourth_block (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (hk : k ≤ n) (ht : 0 ≤ t) :
    Expected volume (fun V => quartic V * block Z k n t V) (k * growth b I (fourth f₀) t) := by
  have hu (i : Fin k) :
      Expected volume (fun V => ‖V i‖^4 * block Z k n t V) (growth b I (fourth f₀) t) := by
    rw [block,dif_pos hk]
    have he := hz.fourth_coordinate h hn ht (Fin.castLEEmb hk i)
    obtain ⟨hj,he'⟩ := selection_test hz.density (hz.entropy n hn t ht) (hz.symmetric hn ht)
      hk (Fin.castLEEmb hk) ((continuous_apply i).norm.pow 4).measurable
    exact ⟨hj.mp he.integrable,he'.symm.trans_le he.le⟩
  simp only [quartic,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ (fun i _ => (hu i).integrable),?_⟩
  rw [integral_finset_sum _ (fun i _ => (hu i).integrable)]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => (hu i).le

theorem Limit.fourth_block (hu : Limit Z φ U) (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (k : ℕ) (ht : 0 ≤ t) :
    Expected volume (fun V => quartic V * U k t V) (k * growth b I (fourth f₀) t) := by
  have hc := hu.converges hz k ht
  refine quartic_fatou hc.closed (mul_nonneg (Nat.cast_nonneg _)
    (growth_nonneg (fourth_nonneg hz.density))) ?_
  intro m
  obtain ⟨_,hl⟩ := quartic_test k m
  refine le_of_tendsto (hc.test hl.smooth.continuous.measurable hl.value) ?_
  filter_upwards [large hu.strict k] with j hj
  have hk := Nat.le_of_succ_le hj.2
  have hv := hz.member hj.1 hk ht
  have he := hz.fourth_block h hj.1 hk ht
  refine le_trans (integral_mono_ae (quartic_bounded hv.integrable m) he.integrable ?_) he.le
  filter_upwards [hv.nonneg] with V hV
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (quartic_nonneg V)
    (mask_range m V).2) hV

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
