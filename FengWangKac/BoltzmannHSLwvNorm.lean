import FengWangKac.BoltzmannHSLwvConverge

/-! # Normalization of the smooth one-particle approximations -/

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

def weightMass (m : ℕ) (f : Velocity → ℝ) := ∫ v, floored m f v

def normalizeOne (m : ℕ) (f : Velocity → ℝ) (v : Velocity) :=
  (weightMass m f)⁻¹ * floored m f v

theorem weightMass_pos (hf : Density f₁) (m : ℕ) : 0 < weightMass m f₁ := by
  have hi := floored_int hf m
  refine (integral_pos_iff_support_of_nonneg (fun v => (floored_pos hf m v).le) hi).mpr ?_
  have hh : Function.support (floored m f₁) = univ :=
    Set.eq_univ_of_forall fun v => (floored_pos hf m v).ne'
  rw [hh]
  exact isOpen_univ.measure_pos volume univ_nonempty

theorem mass_tendsto (hf : Density f₁) :
    Tendsto (fun m => weightMass m f₁) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) (floored_limit hf)
  rw [weightMass,← hf.mass,dist_eq_norm,← integral_sub (floored_int hf m) hf.integrable]
  exact norm_integral_le_integral_norm _

theorem normalized_density (hf : Density f₁) (m : ℕ) :
    PositiveDensity (normalizeOne m f₁) := by
  refine ⟨fun v => mul_pos (inv_pos.mpr (weightMass_pos hf _)) (floored_pos hf _ _),?_⟩
  unfold normalizeOne
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (weightMass_pos hf m).ne'

theorem normalized_datum (hf : Density f₁) (m : ℕ) :
    ∃ C L, Datum (normalizeOne m f₁) C (1/(2*1)) L := by
  have hh : ContDiff ℝ 2 (normalizeOne m f₁) :=
    contDiff_const.mul (floored_smooth hf m)
  refine compact_datum thermal_input (normalized_density hf m) hh
    (mul_pos (inv_pos.mpr (weightMass_pos hf m)) (scale_pos m)) ?_
  refine (localize_compact m (mollifyOne m f₁)).mono fun v hv => ?_
  intro h
  exact hv (show (normalizeOne m f₁ v - _ * thermal 1 0 v) = 0 from by
    change localize m (mollifyOne m f₁) v = 0 at h
    rw [normalizeOne,floored,h]
    ring)

theorem normalized_limit (hf : Density f₁) :
    Tendsto (fun m => velocityL1 (normalizeOne m f₁) f₁) atTop (𝓝 0) := by
  refine scheffe hf (fun m => (normalized_density hf m).integrable)
    (fun m v => ((normalized_density hf m).pos v).le) ?_ tendsto_const_nhds
    (fun m => (normalized_density hf m).mass.le)
  filter_upwards [floored_ae hf] with v hv
  simpa only [inv_one,one_mul] using ((mass_tendsto hf).inv₀ one_ne_zero).mul hv

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
