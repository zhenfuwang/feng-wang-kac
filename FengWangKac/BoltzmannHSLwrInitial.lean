import FengWangKac.BoltzmannHSLwrRate

/-! # Initial fourth moments for symmetric tensor laws -/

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

def fourth (f : Velocity → ℝ) := ∫ v, ‖v‖^4 * f v

theorem fourth_int (hf : PositiveDensity f₀) (hb : TwoGaussians f₀ c C₀ a A₀) :
    Integrable (fun v => ‖v‖^4 * f₀ v) := by
  refine (moment_int hf hb (show 0 < 4 by decide)).mono'
    ((measurable_id.norm.pow_const 4).aemeasurable.mul hf.integrable.aemeasurable
      ).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf.pos _).le),
    show 4 = 2 * 2 by norm_num,pow_mul,pow_mul,bracket_sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
    (le_add_of_nonneg_left zero_le_one) _) (hf.pos _).le

theorem fourth_nonneg (hf : PositiveDensity f₀) : 0 ≤ fourth f₀ :=
  integral_nonneg (fun _ => mul_nonneg (by positivity) (hf.pos _).le)

theorem quartic_nonneg (V : Configuration n) : 0 ≤ quartic V :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem clipped_nonneg (hf : FisherLaw F I) (m : ℕ) :
    0 ≤ expect F (mask m * quartic) := by
  apply integral_nonneg_of_ae
  filter_upwards [hf.nonneg] with V hV
  exact mul_nonneg (mul_nonneg (mask_range m V).1 (quartic_nonneg V)) hV

theorem quartic_tensor (hf : PositiveDensity f₀) (hi : Integrable (fun v => ‖v‖^4 * f₀ v))
    (n : ℕ) : Integrable (fun V : Configuration n => quartic V * tensorDensity f₀ V) ∧
      expect (tensorDensity (N := n) f₀) quartic = n * fourth f₀ := by
  have hm (i : Fin n) := tensorDensity_coordinate (g := fun v => ‖v‖^4)
    hf.integrable hf.mass hi i
  simp only [expect,quartic,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ (fun j _ => (hm j).1),?_⟩
  rw [integral_finset_sum _ (fun j _ => (hm j).1)]
  simp [fun i => (hm i).2,fourth]

theorem quartic_bounded (hf : Integrable F) (m : ℕ) :
    Integrable (fun V => mask m V * quartic V * F V) := by
  obtain ⟨_,h⟩ := quartic_test n m
  exact hf.bdd_mul h.smooth.continuous.aestronglyMeasurable ⟨_,h.value⟩

theorem Chain.fourth_initial (hz : Chain b γ f₀ I Z)
    (h : Integrable (fun v => ‖v‖^4 * f₀ v)) (hn : 2 ≤ n) (m : ℕ) :
    expect (Z n 0) (mask m * quartic) ≤ n * fourth f₀ := by
  obtain ⟨_,_,hw⟩ := hz.equation
  obtain ⟨hi,he⟩ := quartic_tensor hz.density h n
  rw [← he]
  refine integral_mono_ae (quartic_bounded (hz.full_law hn le_rfl).integrable m) hi ?_
  filter_upwards [(hw n hn).initial] with V hv
  rw [hv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (quartic_nonneg V)
    (mask_range m V).2) (tensorDensity_pos hz.density.pos V).le

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
