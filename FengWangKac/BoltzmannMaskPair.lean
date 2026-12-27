import FengWangKac.BoltzmannShellSplit

/-! # Dissipation gain on a close pair with an invariant configuration weight -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {Z Y : Configuration n → ℝ}
variable {β : Fin n → Fin n → Configuration n → ℝ}
variable {B₀ : ℝ}
open Sums

theorem closePair_integrable (hF : Integrable F) (ρ : ℝ) (i j : Fin n) :
    Integrable (fun V => F V * closePair ρ (extract i j V)) := by
  have hm := (closePair_measurable ρ).comp (continuous_extract i j).measurable
  refine hF.mono (hF.1.mul hm.aestronglyMeasurable) ?_
  filter_upwards with V
  have hp := closePair_range ρ (extract i j V)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp.1]
  exact mul_le_of_le_one_right (abs_nonneg _) hp.2

theorem Jump.Mask.weighted {hi : i ≠ j} (hp : (W.particle hi).Mask Z)
    {H : Configuration n → ℝ} (hH : Integrable H) : Integrable (fun V => Z V * H V) :=
  hH.bdd_mul hp.measurable.aestronglyMeasurable
    ⟨1,fun V => (Real.norm_of_nonneg (hp.range V).1).trans_le (hp.range V).2⟩

theorem Jump.Mask.pair_integral {hi : i ≠ j} (hp : (W.particle hi).Mask Z)
    {H : Configuration n → ℝ} {U : Attempt n → ℝ}
    (hui : Integrable U (W.particle hi).law)
    (hu : ∀ V, (∫ σ, (W.particle hi).rate (V,σ)*U (V,σ) ∂surface) = H V) :
    (∫ z, Z z.1 * U z ∂(W.particle hi).law) = ∫ V, Z V * H V := by
  rw [Jump.disintegrate (hp.integrable hui)]
  simp only [mul_left_comm ((W.particle hi).rate _) (Z _),integral_const_mul,hu]

def weightedCost (W : Rate) (F : Configuration n → ℝ) (f : Velocity → ℝ)
    {i j : Fin n} (hi : i ≠ j) (Z : Configuration n → ℝ) :=
  ∫ z, Z z.1 * (W.particle hi).costFlux F (tensorDensity f) z ∂(W.particle hi).law

theorem SoftPart.mask_pair_of_input (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : ShellInput W b f a m L) (hr : ρ ≤ 1) (hi : i ≠ j)
    (hp : (W.particle hi).Mask Z) (hF : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (ht : (W.particle hi).FiniteTerms F (tensorDensity f)) :
    (∫ V, Z V * (F V * excess W f (extract i j V))) - weightedCost W F f hi Z ≤
      gainConstant m L b.betaTwo * ρ * ∫ V, Z V * (F V * closePair ρ (extract i j V)) := by
  have hq := hf.active.square_finite hf.density h.bounded hi hF
  have he := hp.dissipation ht hn (tensorDensity_pos hf.density.pos) hq
  rw [hp.pair_integral ht.excess (excessPair_integral hf.density W F hi),
    hp.pair_integral hq (squareGainLog_integral hf.density W F hi)] at he
  refine he.trans ?_
  rw [← integral_const_mul]
  refine integral_mono_ae (hp.weighted (hf.active.square_integrable hf.density h.bounded hi hF))
    ((hp.weighted (closePair_integrable hF ρ i j)).const_mul _) ?_
  filter_upwards [hn] with V hv
  rw [mul_left_comm (gainConstant _ _ _ * ρ) (Z V),mul_left_comm (gainConstant _ _ _ * ρ) (F V)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hf.square_near hW hr _) hv) (hp.range _).1

theorem SoftPart.mask_pair (h : SoftPart b γ W K) (hW : BelowSpeed W ρ)
    (hf : RegularSlice f a m L) (hr : ρ ≤ 1) (hi : i ≠ j)
    (hp : (W.particle hi).Mask Z) (hF : Integrable F) (hn : ∀ᵐ V ∂volume, 0 ≤ F V)
    (ht : (W.particle hi).FiniteTerms F (tensorDensity f)) :
    (∫ V, Z V * (F V * excess W f (extract i j V))) - weightedCost W F f hi Z ≤
      gainConstant m L b.betaTwo * ρ * ∫ V, Z V * (F V * closePair ρ (extract i j V)) :=
  SoftPart.mask_pair_of_input h hW (hf.shellInput h) hr hi hp hF hn ht

end FengWangKac.Boltzmann
