import FengWangKac.BoltzmannRelaxationPartner

/-! # A mixed moment bound using only the energy and the cubic integral -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def mixed (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  weight 3 f p.1 * partnerCost γ f p.1 p.2

theorem mixed_eq (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :
    mixed γ f p = product f f p * charge (bracket p.1) (bracket p.2) (speed p ^ (γ+2)) := by
  unfold mixed partnerCost charge weight product
  simp only [Prod.mk.eta]
  ring

theorem mixed_nonneg (hf : PositiveDensity f) (γ : ℝ) (p : Pair) :
    0 ≤ mixed γ f p := by
  rw [mixed_eq]
  exact mul_nonneg (mul_nonneg (hf.pos _).le (hf.pos _).le)
    (charge_nonneg (bracket_pos _).le _ _)

theorem mixed_measurable (hm : Measurable f) (γ : ℝ) : Measurable (mixed γ f) := by
  have hb : Continuous bracket := by unfold bracket; fun_prop
  have hs := continuous_speed.measurable
  unfold mixed partnerCost weight
  simp only [Prod.mk.eta]
  fun_prop

theorem mixed_mean (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) :
    Expected volume (mixed γ f) ((moment 2 f + radialCost γ B) * moment 3 f) := by
  have hm := mixed_measurable hf.continuous.measurable γ
  have hi (v : Velocity) := (partner_mean hf hγ hB v).scale (weight_nonneg hf.density 3 v)
  have hj := (weight_int hf (by decide : 0 < (3:ℕ))).const_mul (moment 2 f + radialCost γ B)
  have he (v : Velocity) : (∫ w, mixed γ f (v,w)) ≤
      (moment 2 f + radialCost γ B) * weight 3 f v := (hi v).le.trans_eq (mul_comm _ _)
  have hk : Integrable (fun v => ∫ w, mixed γ f (v,w)) := by
    refine hj.mono' hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (integral_nonneg (fun w => mixed_nonneg hf.density γ (v,w)))]
    exact he v
  have hh : Integrable (mixed γ f) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun v => (hi v).integrable),?_⟩
    simp_rw [Real.norm_of_nonneg (mixed_nonneg hf.density γ _)]
    exact hk
  refine ⟨hh,?_⟩
  exact (integral_prod _ hh).trans_le ((integral_mono hk hj he).trans_eq (integral_const_mul _ _))

end Relaxation

end FengWangKac.Boltzmann
