import FengWangKac.BoltzmannHSLxcIdentify

/-! # Recovery from Gaussian convolution under weak one-label Fisher bounds -/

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

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

open Relaxation

open Appendix

theorem blur_point_distance (hf : Density f₁) (hg : Density g₁) (ha : 0 < a) (v : Velocity) :
    |blur a f₁ v - blur a g₁ v| ≤ thermalScale a * velocityL1 f₁ g₁ := by
  let G := fun w => thermal a w v
  have hm : Measurable G := by unfold G thermal bell; fun_prop
  have hb : ∀ w, ‖G w‖ ≤ thermalScale a := fun w => thermal_bound ha w v
  change |(∫ w, G w ∂velocityLaw f₁) - ∫ w, G w ∂velocityLaw g₁| ≤ _
  rw [hf.law,hg.law,← integral_sub (hf.integrable.bdd_mul hm.aestronglyMeasurable ⟨_,hb⟩)
    (hg.integrable.bdd_mul hm.aestronglyMeasurable ⟨_,hb⟩),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hf.integrable.sub hg.integrable).abs.const_mul _)
    ?_).trans_eq (integral_const_mul _ _)
  filter_upwards with w
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (f₁ w-g₁ w)]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

theorem blur_point_limit (hf : Density f₁) (hs : ∀ n, Density (seq n)) (ha : 0 < a)
    (hl : Tendsto (fun n => velocityL1 (seq n) f₁) atTop (𝓝 0)) (v : Velocity) :
    Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (blur a f₁ v)) := by
  have hh := hl.const_mul (thermalScale a)
  rw [mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact blur_point_distance (hs n) hf ha v) hh

theorem blur_strong_limit (hf : Density f₁) (hs : ∀ n, Density (seq n)) (ha : 0 < a)
    (hl : Tendsto (fun n => velocityL1 (seq n) f₁) atTop (𝓝 0)) :
    Tendsto (fun n => velocityL1 (blur a (seq n)) (blur a f₁)) atTop (𝓝 0) := by
  have hp := blur_positive hf ha
  have hq (n) := blur_positive (hs n) ha
  have hd : Density (blur a f₁) :=
    ⟨(blur_regular hf ha).measurable,fun _ => (hp.pos _).le,hp.integrable,hp.mass⟩
  exact scheffe hd (fun n => (hq n).integrable) (fun n _ => ((hq n).pos _).le)
    (ae_of_all _ (blur_point_limit hf hs ha hl)) tendsto_const_nhds (fun n => (hq n).mass.le)

theorem blur_recovery (hf : Density f₁) (hI : 0 ≤ I)
    (hi : ParticleFisherBound (tensorDensity (N := 1) f₁) I) :
    ∃ K, ∀ a > 0, velocityL1 (blur a f₁) f₁ ≤ K * (2 * √a) := by
  obtain ⟨C,_,h⟩ := smooth_law
  obtain ⟨g,hl,hg⟩ := h f₁ I hf hI hi
  have hs (n) : Density (g n) := by
    obtain ⟨_,_,_,_,_,hd,_⟩ := hg n
    exact Density.of_slice hd
  let K := 1 + C*(1+I^2)/4
  refine ⟨K,fun a ha => ?_⟩
  have ht (n : ℕ) : velocityL1 (blur a (g n)) (g n) ≤ K * (2 * √a) := by
    obtain ⟨_,_,_,_,_,hd,hb⟩ := hg n
    have he : Expected volume (energyDensity (amplitude (g n))) (C*(1+I^2)/4) := by
      unfold Fisher.information at hb
      exact ⟨amplitude_energy_int hd,by linarith only [hb]⟩
    have hc := Appendix.slice_c1 hd
    have hu : TranslationBound (g n) K := translation hc (gradient_bound hd he)
    exact hu.approximate hd.density hc.continuous ha
  have hh := (blur_strong_limit hf hs ha hl).add (hl.add_const (K * (2 * √a)))
  rw [zero_add,zero_add] at hh
  refine ge_of_tendsto' hh fun n => ?_
  have h₁ := (blur_positive hf ha).integrable
  have h₂ := (blur_positive (hs n) ha).integrable
  have h₃ := (hs n).integrable
  have h₄ := l1_triangle h₁ hf.integrable h₂
  have h₅ := l1_triangle hf.integrable h₂ h₃
  rw [velocityL1_comm (blur a f₁) (blur a (g n))] at h₄
  rw [velocityL1_comm f₁ (g n)] at h₅
  linarith only [h₄,h₅,ht n]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
