import FengWangKac.BoltzmannHSLwrGrowth

/-! # Per-label fourth moment estimates for every particle number -/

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

theorem quartic_fatou (hf : FisherLaw F I) (hk : 0 ≤ K)
    (h : ∀ m, expect F (mask m * quartic) ≤ K) :
    Expected volume (fun V => quartic V * F V) K := by
  let X := fun m V => mask m V * quartic V * F V
  have hn (m : ℕ) : 0 ≤ᵐ[volume] X m :=
    hf.nonneg.mono fun _ hv => mul_nonneg (mul_nonneg (mask_range m _).1 (quartic_nonneg _)) hv
  have hl : ∀ᵐ V ∂volume, Tendsto (fun m => X m V) atTop (𝓝 (quartic V * F V)) := by
    filter_upwards with V
    simpa only [one_mul] using
      ((Sharp.First.cut_limit (FengWangKac.energy V)).mul_const (quartic V)).mul_const (F V)
  have hu : liminf (fun m => ENNReal.ofReal (∫ V, X m V)) atTop ≤ ENNReal.ofReal K :=
    liminf_le_of_frequently_le ((Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (h m)).frequently)
  obtain ⟨hi,he⟩ := KacDiagonal.fatou_limit (fun m => quartic_bounded hf.integrable m) hn hl
    (hu.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hk).mp (he.trans hu)⟩

theorem Chain.fourth_total (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (ht : 0 ≤ t) :
    Expected volume (fun V => quartic V * Z n t V) (n * growth b I (fourth f₀) t) :=
  quartic_fatou (hz.full_law hn ht) (mul_nonneg (Nat.cast_nonneg _)
    (growth_nonneg (fourth_nonneg hz.density))) (hz.fourth_clipped h hn ht)

theorem Chain.fourth_coordinate (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (ht : 0 ≤ t) (i : Fin n) :
    Expected volume (fun V => ‖V i‖^4 * Z n t V) (growth b I (fourth f₀) t) := by
  have hf := hz.full_law hn ht
  have he := hz.fourth_total h hn ht
  have hu : Integrable (fun V => ‖V i‖^4 * Z n t V) := by
    refine he.integrable.mono' (((continuous_apply i).norm.pow 4).aestronglyMeasurable.mul
      hf.integrable.aestronglyMeasurable) ?_
    filter_upwards [hf.nonneg] with V hV
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hV)]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (fun j _ => show 0 ≤ ‖V j‖^4 by positivity) (Finset.mem_univ i)) hV
  have hv : Integrable (fun V => Z n t V * ‖V i‖^4) := by simpa only [mul_comm] using hu
  have hh := (sum_marginal (g := fun v => ‖v‖^4) (hz.symmetric hn ht) hv).2
  refine ⟨hu,le_of_mul_le_mul_left ?_ (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))⟩
  simp only [marginalMean,mul_comm (Z n t _)] at hh
  exact hh.symm.trans_le he.le

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
