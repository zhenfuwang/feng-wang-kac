import FengWangKac.BoltzmannUniformDensity

/-! # The surviving initial mass and the absolutely continuous remainder -/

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
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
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
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

def rest (W : Rate) (L : ℝ) (μ : Measure Velocity) (t : ℝ) :=
  Measure.sum (fun n : ℕ => if n = 0 then 0 else
    ENNReal.ofReal (wildCoeff (1-exp (-L*t)) n) • tree W L μ n)

theorem trajectory_split (W : Rate) (L : ℝ) (μ : Measure Velocity) (t : ℝ) :
    trajectory W L μ t = ENNReal.ofReal (exp (-L*t)) • μ + rest W L μ t := by
  ext S hS
  rw [trajectory,mixture,Measure.sum_apply _ hS,ENNReal.tsum_eq_add_tsum_ite 0,
    Measure.add_apply,rest,Measure.sum_apply _ hS,tree,show wildCoeff (1-exp (-L*t)) 0 =
      exp (-L*t) by simp [wildCoeff]]
  congr 1
  apply tsum_congr
  intro i
  split <;> rfl

theorem rest_le (W : Rate) (L : ℝ) (μ : Measure Velocity) (t : ℝ) :
    rest W L μ t ≤ trajectory W L μ t := by
  rw [trajectory_split]
  exact le_add_of_nonneg_left (Measure.zero_le _)

theorem rest_ac (W : Rate) (L : ℝ) (hm : μ ≪ volume) (t : ℝ) :
    rest W L μ t ≪ volume :=
  (Measure.absolutelyContinuous_of_le (rest_le W L μ t)).trans (trajectory_ac _ _ hm t)

theorem rest_finite [IsProbabilityMeasure μ] (h : Clock W L) (ht : 0 ≤ t) :
    IsFiniteMeasure (rest W L μ t) := by
  haveI := trajectory_prob (μ := μ) h ht
  exact ⟨(rest_le _ _ _ _ _).trans_lt (measure_lt_top _ _)⟩

def density (W : Rate) (L : ℝ) (f : Velocity → ℝ) (t : ℝ) (v : Velocity) :=
  exp (-L*t)*f v + ((rest W L (velocityLaw f) t).rnDeriv volume v).toReal

theorem density_lower (W : Rate) (L : ℝ) (f : Velocity → ℝ) (t : ℝ) (v : Velocity) :
    exp (-L*t)*f v ≤ density W L f t v :=
  le_add_of_nonneg_right ENNReal.toReal_nonneg

theorem density_meas (W : Rate) (L : ℝ) (hm : Measurable f) (t : ℝ) :
    Measurable (density W L f t) :=
  (measurable_const.mul hm).add (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem density_law (h : Clock W L) (hf : PositiveDensity f) (hm : Measurable f) (ht : 0 ≤ t) :
    velocityLaw (density W L f t) = trajectory W L (velocityLaw f) t := by
  haveI := velocityLaw_prob hf
  haveI := rest_finite (μ := velocityLaw f) h ht
  let ρ := rest W L (velocityLaw f) t
  have ha : ρ ≪ volume := rest_ac _ _ (withDensity_absolutelyContinuous _ _) _
  have he : (fun v => ENNReal.ofReal (density W L f t v)) =ᵐ[volume]
      (fun v => ENNReal.ofReal (exp (-L*t))*ENNReal.ofReal (f v)) + ρ.rnDeriv volume := by
    filter_upwards [ρ.rnDeriv_lt_top volume] with v hv
    unfold density
    rw [Pi.add_apply,ENNReal.ofReal_add (mul_pos (exp_pos _) (hf.pos v)).le
      ENNReal.toReal_nonneg,ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_toReal hv.ne]
  rw [velocityLaw,withDensity_congr_ae he,withDensity_add_right _ (ρ.measurable_rnDeriv volume),
    Measure.withDensity_rnDeriv_eq _ _ ha,trajectory_split]
  exact congrArg (fun m => m + ρ) (withDensity_smul _ hm.ennreal_ofReal)

end Uniformization

end FengWangKac.Boltzmann
