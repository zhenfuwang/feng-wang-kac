import FengWangKac.BoltzmannRate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # Angular densities and the finite second angular moment assumption -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}

theorem measurable_dot (σ : Direction) : Measurable (dot σ) :=
  (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).measurable

theorem abs_dot (σ τ : Direction) : |dot σ τ| ≤ 1 := by
  simpa only [dot,unit_norm,mul_one] using abs_real_inner_le_norm (σ : Velocity) (τ : Velocity)

theorem angular_integrable {b : ℝ → ℝ} (σ τ : Direction)
    (h : Integrable (fun ζ => b (dot σ ζ)) surface) :
    Integrable (fun ζ => b (dot τ ζ)) surface := by
  obtain ⟨R,hR⟩ := move_axis σ τ
  refine ((turn_preserving R).integrable_comp_emb (turn R).measurableEmbedding).mp ?_
  have he (ζ) : dot τ (turn R ζ) = dot σ ζ := by
    change ⟪(τ : Velocity),R ζ⟫_ℝ = _
    rw [← hR,R.inner_map_map]
    rfl
  simpa only [Function.comp_def,he] using h

def secondWeight (b : ℝ → ℝ) (c : ℝ) := (1-c^2) * b c

/-- The surface density is evaluated at the scattering cosine. -/
structure Angular where
  value : ℝ → ℝ
  measurable : Measurable value
  nonneg : ∀ c, 0 ≤ value c
  positive : 0 < ∫ σ, secondWeight value (dot pole σ) ∂surface

instance : CoeFun Angular (fun _ => ℝ → ℝ) := ⟨Angular.value⟩

namespace Angular

def betaTwo (b : Angular) := ∫ σ, secondWeight b (dot pole σ) ∂surface

def Folded (b : Angular) : Prop := ∀ c, b c ≠ 0 → c ∈ Ico (0:ℝ) 1

def Cutoff (b : Angular) : Prop := Integrable (fun σ => b (dot pole σ)) surface

def mass (b : Angular) := ∫ σ, b (dot pole σ) ∂surface

theorem second_pos (b : Angular) : 0 < b.betaTwo := b.positive

theorem second_integral (b : Angular) (σ : Direction) :
    (∫ τ, secondWeight b (dot σ τ) ∂surface) = b.betaTwo :=
  angular_integral _ _ _

theorem second_integrable (b : Angular) (σ : Direction) :
    Integrable (fun τ => secondWeight b (dot σ τ)) surface :=
  Integrable.of_integral_ne_zero ((b.second_integral σ).trans_ne b.second_pos.ne')

theorem second_nonneg (b : Angular) (σ τ : Direction) :
    0 ≤ secondWeight b (dot σ τ) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_dot σ τ) 2
  rw [sq_abs,one_pow] at h
  exact mul_nonneg (sub_nonneg.mpr h) (b.nonneg _)

theorem integral (b : Angular) (σ : Direction) :
    (∫ τ, b (dot σ τ) ∂surface) = b.mass := angular_integral _ _ _

variable {b : Angular}

theorem Cutoff.integrable (h : b.Cutoff) (σ : Direction) :
    Integrable (fun τ => b (dot σ τ)) surface :=
  angular_integrable (b := b) pole σ h

theorem Cutoff.mass_bound (h : b.Cutoff) : b.betaTwo ≤ b.mass := by
  apply integral_mono (b.second_integrable pole) (h.integrable pole)
  intro σ
  exact mul_le_of_le_one_left (b.nonneg _) (sub_le_self _ (sq_nonneg _))

theorem Cutoff.mass_pos (h : b.Cutoff) : 0 < b.mass := b.second_pos.trans_le h.mass_bound

end Angular
end FengWangKac.Boltzmann
