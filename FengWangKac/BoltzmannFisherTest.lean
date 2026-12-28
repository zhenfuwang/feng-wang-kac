import FengWangKac.BoltzmannFisherMeasurable

/-! # Testing the collision operator and its velocity derivative simultaneously -/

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

structure Test (φ : Velocity → Velocity) (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  vector : Measurable φ
  scalar : Measurable ψ
  first : ∀ v, ‖φ v‖ ≤ K*linearEnergy v
  value : ∀ v, |ψ v| ≤ K*linearEnergy v

theorem Test.bound (h : Test φ ψ K) (hf : LogSlice f c C a A L) (γ : ℝ) (x : Event) :
    |testing γ f φ ψ x| ≤ (responseCost γ C L + 2*C^2)*K *
      (pairBell a x.1 * pairSize x.1 ^ 2) := by
  have hk := h.nonneg
  have hp : 0 ≤ pairBell a x.1 := (exp_pos _).le
  have hs := pairSize_pos x.1
  have hr := responseCost_nonneg hf.logControl.nonneg γ C
  have he := mul_le_mul_of_nonneg_left (pairSize_left x.1) hk
  have h₁ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (response_bound hf γ x) ((h.first x.1.1).trans he) (norm_nonneg _) (by positivity))
  have h₂ := mul_le_mul (massChange_bound hf x) ((h.value x.1.1).trans he)
    (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add h₁ h₂).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (pairSize_one x.1)
    (by positivity : 0 ≤ 2*C^2*pairBell a x.1*K*pairSize x.1)]

theorem Test.integrable (h : Test φ ψ K) (hf : Datum f C a L) (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (testing γ f φ ψ) (full b γ).law := by
  have hr := responseCost_nonneg hf.slice.logControl.nonneg γ C
  have hk := h.nonneg
  exact cutoff_integrable hc hf.decay hγ (testing_measurable hf _ h.vector h.scalar)
    (by positivity : 0 ≤ (responseCost γ C L + 2*C^2)*K) (h.bound hf.slice γ)

theorem information_test (hf : Datum f C a L) :
    Test (fun v => (2:ℝ) • logGradient f v) (fun v => -‖logGradient f v‖^2) (2*L+L^2) := by
  have hl := hf.slice.logControl.nonneg
  have hm := measurable_score hf
  refine ⟨by positivity,measurable_const.smul hm,(hm.norm.pow_const (2:ℕ)).neg,fun v => ?_,fun v => ?_⟩
  · rw [norm_smul,Real.norm_of_nonneg zero_le_two,add_mul,mul_assoc]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (score_bound hf.slice.logControl v) zero_le_two)
      (mul_nonneg (sq_nonneg _) (linearEnergy_pos _).le)
  rw [abs_neg,abs_of_nonneg (sq_nonneg _),add_mul]
  exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (linearEnergy_pos _).le)
    (score_square hf.slice.logControl v)

theorem variation_eq (γ : ℝ) (f : Velocity → ℝ) :
    variation γ f =
      testing γ f (fun v => (2:ℝ) • logGradient f v) (fun v => -‖logGradient f v‖^2) := by
  funext x
  simp only [variation,work,testing,massChange,before,real_inner_smul_right]
  ring

end Fisher

end FengWangKac.Boltzmann
