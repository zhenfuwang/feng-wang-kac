import FengWangKac.BoltzmannEntropySupportGibbs

/-! # Smooth compactly supported logarithms for the entropy representation -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace EntropySupport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Transport Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}
variable {x₂ y₂ z₂ : State n} {V : Configuration n} {D₁ : Set (Configuration n)}
variable {F₂ G₂ H₂ : Configuration n → ℝ} {E₀ : Set Velocity}
variable {ℓ : ℝ} {ξ : Velocity → ℝ}

open Fisher.LocalCap

def cropped (g : Velocity → ℝ) (n : ℕ) := localize n (mollifyOne n g)

theorem cropped_nn (hg : Density g) (n : ℕ) (v : Velocity) : 0 ≤ cropped g n v :=
  (localize_range (mollifyOne_nonneg hg _) _ v).1

theorem cropped_mass (hg : Density g) (n : ℕ) : Expected volume (cropped g n) 1 := by
  have he : Expected volume (mollifyOne n g) 1 := ⟨mollifyOne_int hg n,(mollifyOne_mass hg n).le⟩
  exact he.mono (localize_smooth (mollifyOne_smooth hg _) _).continuous.measurable
    (cropped_nn hg n) (fun v => (localize_range (mollifyOne_nonneg hg _) n v).2)

theorem cropped_limit (hg : Density g) :
    ∀ᵐ v ∂volume, Tendsto (fun n => cropped g n v) atTop (𝓝 (g v)) := by
  filter_upwards [floored_ae hg] with v hv
  have hs : Tendsto ParticleFI.scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h := hv.sub (hs.mul_const (thermal 1 0 v))
  simpa only [floored,add_sub_cancel_right,zero_mul,sub_zero] using h

def logarithm (δ : ℝ) (g : Velocity → ℝ) (v : Velocity) :=
  log (1 + g v / (δ * reference v))

theorem log_argument (hd : 0 < δ) (hg : 0 ≤ g v₀) :
    1 ≤ 1 + g v₀ / (δ * reference v₀) :=
  le_add_of_nonneg_right (div_nonneg hg (mul_pos hd (reference_density.pos _)).le)

theorem logarithm_probe (hd : 0 < δ) (hg : Density g) (n : ℕ) :
    ∃ p : Observable, p.ψ = logarithm δ (cropped g n) := by
  have h₀ : ContDiff ℝ 2 reference := thermal_input.smooth
  have h₁ : ContDiff ℝ 2 (cropped g n) := localize_smooth (mollifyOne_smooth hg _) _
  have hl : ContDiff ℝ 2 (logarithm δ (cropped g n)) :=
    (contDiff_const.add (h₁.div (contDiff_const.mul h₀)
      (fun v => (mul_pos hd (reference_density.pos v)).ne'))).log
        (fun v => (zero_lt_one.trans_le (log_argument hd (cropped_nn hg n v))).ne')
  have hc : HasCompactSupport (logarithm δ (cropped g n)) := by
    refine (localize_compact n (mollifyOne n g)).mono ?_
    intro v hv
    contrapose! hv
    have hv : cropped g n v = 0 := not_ne_iff.mp hv
    simp [Function.mem_support,logarithm,hv]
  obtain ⟨K,hK⟩ := test_bound hl hc
  have hs : SmoothProbe (logarithm δ (cropped g n)) K K := by
    refine ⟨⟨hl.continuous.measurable,hK.nonneg,fun v w => ?_⟩,hl,fun v => ?_⟩
    · simpa only [add_sub_add_right_eq_sub] using (shifted_observable hK).bound v w
    exact ⟨Real.log_nonneg (log_argument hd (cropped_nn hg n v)),
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK.value v)⟩
  exact ⟨⟨_,_,_,hs⟩,rfl⟩

end EntropySupport
end FengWangKac.Boltzmann
