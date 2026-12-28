import FengWangKac.BoltzmannFisherFirstVariation

/-! # A common integration by parts domain for densities and cutoff collision terms -/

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

structure Domain (g : Velocity → ℝ) : Prop where
  diff : Differentiable ℝ g
  tested : ∀ {φ ψ K}, Test φ ψ K → Integrable (action φ ψ g)

theorem operator_domain (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) : Domain (Q (full b γ) f f) :=
  ⟨operator_diff hf hb hc hγ,fun h => (h.action hf hb hc hγ).1⟩

theorem density_domain (hf : Datum f C a L) : Domain f := by
  have h := hf.relative
  refine ⟨h.diff,?_⟩
  intro φ ψ K ht
  have hk := ht.nonneg
  have hl := hf.nonneg
  have hs : Integrable (fun v => ψ v * f v) := by
    refine ((moment_int hf.density hf.slice.bounds (show 0 < 2 by decide)).const_mul K).mono'
      (ht.scalar.mul hf.smooth.continuous.measurable).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (hf.density.pos v).le,Real.norm_eq_abs,bracket_sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ht.value v) (hf.density.pos v).le
  refine hs.add (show Integrable (fun v => fderiv ℝ f v (φ v)) from ?_)
  have hm : Measurable (fun v => fderiv ℝ f v (φ v)) :=
    ((continuous_fst.clm_apply continuous_snd) :
      Continuous (fun z : (Velocity →L[ℝ] ℝ) × Velocity => z.1 z.2)).measurable.comp
        (h.diff'.continuous.measurable.prodMk ht.vector)
  refine ((moment_int hf.density hf.slice.bounds (show 0 < 3 by decide)).const_mul (L*K)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hf.density.pos v
  have hb := bracket_pos v
  refine ((fderiv ℝ f v).le_opNorm (φ v)).trans
    ((mul_le_mul (h.first v) (ht.first v) (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [linearEnergy,← bracket_sq]
  ring

theorem Domain.weighted (hg : Domain g) (hm : Measurable ψ)
    (hk : 0 ≤ K) (hp : ∀ v, |ψ v| ≤ K*linearEnergy v) :
    Integrable (fun v => ψ v * g v) := by
  have ht : Test (fun _ => 0) ψ K := ⟨hk,measurable_const,hm,fun v => by
    rw [norm_zero]; exact mul_nonneg hk (linearEnergy_pos _).le,hp⟩
  have hi := hg.tested ht
  unfold action at hi
  simpa only [map_zero,add_zero] using hi

theorem Domain.directional (hg : Domain g) (hm : Measurable ψ)
    (hk : 0 ≤ K) (hp : ∀ v, |ψ v| ≤ K*linearEnergy v) (hξ : ‖ξ‖ = 1) :
    Integrable (fun v => ψ v * fderiv ℝ g v ξ) := by
  have ht : Test (fun v => ψ v • ξ) (fun _ => 0) K := by
    refine ⟨hk,hm.smul measurable_const,measurable_const,fun v => ?_,fun v => ?_⟩
    · simpa only [norm_smul,hξ,mul_one,Real.norm_eq_abs] using hp v
    rw [abs_zero]
    exact mul_nonneg hk (linearEnergy_pos _).le
  have hi := hg.tested ht
  unfold action at hi
  simpa only [map_smul,smul_eq_mul,zero_mul,zero_add] using hi

end Fisher

end FengWangKac.Boltzmann
