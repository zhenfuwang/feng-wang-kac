import FengWangKac.BoltzmannFisherCoordinates

/-! # The quadratic supporting function for Fisher information -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

open Higher

def traceScore (f : Velocity → ℝ) (v : Velocity) := ∑ i, diagonal f i v

def potential (f : Velocity → ℝ) (v : Velocity) := -‖logGradient f v‖^2 - 2*traceScore f v

theorem trace_test (hf : Datum f C a L) : QuadraticTest (traceScore f) (3*L) := by
  have hl := hf.nonneg
  refine ⟨Finset.measurable_sum _ (fun i _ => (diagonal_test hf i).measurable),
    by positivity,fun v => ?_⟩
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    (diagonal_test hf i).bound v)).trans_eq ?_)
  simp
  ring

theorem potential_test (hf : Datum f C a L) : QuadraticTest (potential f) (L^2+6*L) := by
  have hl := hf.nonneg
  have ht := trace_test hf
  refine ⟨((measurable_score hf).norm.pow_const (2:ℕ)).neg.sub
    (measurable_const.mul ht.measurable),by positivity,fun v => ?_⟩
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,Real.norm_of_nonneg (sq_nonneg _),norm_mul,Real.norm_of_nonneg zero_le_two]
  exact (add_le_add (score_square hf.control v)
    (mul_le_mul_of_nonneg_left (ht.bound v) zero_le_two)).trans_eq (by ring)

theorem derivative_sum (f g : Velocity → ℝ) (v : Velocity) :
    fderiv ℝ g v (logGradient f v) = ∑ i, entry f i v * fderiv ℝ g v (basis i) := by
  simp_rw [entry_apply]
  exact Sharp.Common.expansion _ _

theorem trace_parts (hf : Datum f C a L) (hg : Domain g) :
    Integrable (fun v => fderiv ℝ g v (logGradient f v)) ∧
    Integrable (fun v => traceScore f v * g v) ∧
    (∫ v, fderiv ℝ g v (logGradient f v)) = -∫ v, traceScore f v * g v := by
  simp_rw [derivative_sum,traceScore,Finset.sum_mul]
  refine ⟨integrable_finset_sum _ (fun i _ => hg.entry hf i),
    integrable_finset_sum _ (fun i _ => hg.diagonal hf i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hg.entry hf i),
    integral_finset_sum _ (fun i _ => hg.diagonal hf i),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => coordinate_parts hf hg i)

end Fisher

end FengWangKac.Boltzmann
