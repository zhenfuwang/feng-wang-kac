import FengWangKac.BoltzmannShellDensity
import FengWangKac.BoltzmannClosePair

/-! # An intrinsic near-diagonal hypothesis stable under further localization -/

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

/-- Bounds used by the dyadic argument. The logarithmic cap is required only
on active transitions, and may depend on the particular kernel. -/
structure ShellInput (W : Rate) (b : Angular) (f : Velocity → ℝ) (a m L : ℝ) : Prop
    extends ShellDensity f a m L where
  cap : ∃ D, ∀ p σ, W (p,σ) ≠ 0 → |logIncrement f p σ| ≤ D
  excess : ∀ U : Rate, (∀ z, U z ≤ W z) → Axial U → ∀ p, speed p ≤ 1 →
    |Boltzmann.excess U f p| ≤ softScale m L * b.betaTwo * radialFactor (-3) (speed p)
  square : ∀ U : Rate, (∀ z, U z ≤ W z) → ∀ p, speed p ≤ 1 →
    |squareGainLog U f p| ≤
      softScale m L^2/2 * radialFactor (-3) (speed p) * speed p^2 * b.betaTwo

theorem ShellInput.mono (h : ShellInput W b f a m L) (hw : ∀ z, W' z ≤ W z) :
    ShellInput W' b f a m L := by
  refine ⟨h.toShellDensity,?_,fun U hu => h.excess U (fun z => (hu z).trans (hw z)),
    fun U hu => h.square U (fun z => (hu z).trans (hw z))⟩
  obtain ⟨D,hD⟩ := h.cap
  exact ⟨D,fun p σ hp => hD p σ (((W'.nonneg _).lt_of_ne hp.symm).trans_le (hw _)).ne'⟩

theorem radial_worst (hl : -3 ≤ γ) (hr : 0 ≤ r) (hu : r ≤ 1) :
    radialFactor γ r ≤ radialFactor (-3) r := by
  rcases hr.eq_or_lt with he|hp
  · simp [radialFactor,← he]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hp hu hl) (sq_nonneg _)

theorem RegularSlice.shellInput (hf : RegularSlice f a m L) (h : SoftPart b γ W K) :
    ShellInput W b f a m L := by
  refine ⟨hf.shellDensity,⟨logCap m L,fun p σ _ => hf.log_cap p σ⟩,?_,?_⟩
  · intro U hu ha p hp
    refine (hf.excess_bound h.folded (fun z => (hu z).trans (h.dominated z))
      ha (Rate.bounded_of_le h.bounded hu) p).trans ?_
    exact mul_le_mul_of_nonneg_left (radial_worst h.lower (speed_nonneg _) hp)
      (mul_nonneg (softScale_nonneg _ _) b.second_pos.le)
  intro U hu p hp
  rw [squareGainLog,← Real.norm_eq_abs,← b.second_integral (incoming p),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((b.second_integrable _).const_mul _) ?_
  filter_upwards with σ
  refine (hf.log_square_bound h.folded (fun z => (hu z).trans (h.dominated z)) p σ).trans ?_
  have hh := b.second_nonneg (incoming p) σ
  gcongr
  exact radial_worst h.lower (speed_nonneg _) hp

end FengWangKac.Boltzmann
