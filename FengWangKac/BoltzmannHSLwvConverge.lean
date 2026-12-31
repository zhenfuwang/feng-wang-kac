import FengWangKac.BoltzmannHSLwvFloor

/-! # Convergence of capped densities with a vanishing Maxwellian floor -/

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

open Appendix Fisher Fisher.LocalCap
variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}

theorem floored_ae (hf : Density f₁) :
    ∀ᵐ v ∂volume, Tendsto (fun m => floored m f₁ v) atTop (𝓝 (f₁ v)) := by
  have he := particleMollify_ae_tendsto
    (tensorDensity_integrable (N := 1) hf.integrable).locallyIntegrable
  filter_upwards [single_preserving.quasiMeasurePreserving.ae he] with v hv
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun m => mollifyOne m f₁ v) atTop (𝓝 (f₁ v)) :=
    single_product f₁ v ▸ hv
  have hl := hm.add (hs.mul_const (thermal 1 0 v))
  rw [zero_mul,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [crop_eventually v] with m hx
  simp only [floored,localize,hx,one_mul]

variable {seq : ℕ → Velocity → ℝ}

theorem scheffe (hf : Density f₁) (hi : ∀ m, Integrable (seq m))
    (hp : ∀ m v, 0 ≤ seq m v)
    (he : ∀ᵐ v ∂volume, Tendsto (fun m => seq m v) atTop (𝓝 (f₁ v)))
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1)) (hb : ∀ m, (∫ v, seq m v) ≤ z m) :
    Tendsto (fun m => velocityL1 (seq m) f₁) atTop (𝓝 0) := by
  let Y := fun m v => min (seq m v) (f₁ v)
  have hs : Tendsto (fun m => ∫ v, Y m v) atTop (𝓝 1) := by
    rw [← hf.mass]
    refine tendsto_integral_of_dominated_convergence _ (fun m =>
      ((hi m).aestronglyMeasurable.inf hf.integrable.aestronglyMeasurable))
      hf.integrable (fun m => ae_of_all _ fun v => ?_) ?_
    · rw [Real.norm_of_nonneg (le_min (hp m v) (hf.nonneg v))]
      exact min_le_right _ _
    filter_upwards [he] with v hv
    simpa using hv.min (tendsto_const_nhds (x := f₁ v))
  have hh := (hz.add_const 1).sub (hs.const_mul 2)
  norm_num at hh
  refine squeeze_zero (fun _ => velocityL1_nonneg _ _) (fun m => ?_) hh
  have hy : Integrable (Y m) := (hi m).inf hf.integrable
  have h : (fun v => |seq m v - f₁ v|) = fun v => seq m v + f₁ v - 2*Y m v := by
    funext v
    unfold Y
    rcases le_total (seq m v) (f₁ v) with hv|hv
    · rw [min_eq_left hv,abs_of_nonpos (sub_nonpos.mpr hv)]
      ring
    rw [min_eq_right hv,abs_of_nonneg (sub_nonneg.mpr hv)]
    ring
  rw [velocityL1,h,integral_sub ((hi m).add'' hf.integrable) (hy.const_mul 2),
    integral_add (hi m) hf.integrable,integral_const_mul,hf.mass]
  exact sub_le_sub (add_le_add (hb m) le_rfl) le_rfl

theorem floored_limit (hf : Density f₁) :
    Tendsto (fun m => velocityL1 (floored m f₁) f₁) atTop (𝓝 0) := by
  have hs : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := hs.const_add 1
  rw [add_zero] at hh
  refine scheffe hf (floored_int hf) (fun m v => (floored_pos hf m v).le)
    (floored_ae hf) hh ?_
  intro m
  have ht := thermal_input.density
  refine le_trans (integral_mono (floored_int hf m)
    ((mollifyOne_int hf m).add (ht.integrable.const_mul (scale m)))
    (fun v => add_le_add (localize_range (mollifyOne_nonneg hf m) m v).2 le_rfl)) ?_
  simp only [Pi.add_apply,integral_add (mollifyOne_int hf m)
    (ht.integrable.const_mul (scale m)),integral_const_mul,ht.mass,mollifyOne_mass hf,mul_one,
    le_refl]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
