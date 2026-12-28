import FengWangKac.BoltzmannFisherUniform

/-! # Polynomial initial weights and the three dimensional non-cutoff hypotheses -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ISV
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

def Weighted (f : Velocity → ℝ) (q : ℝ) :=
  ∃ B > 0, ∀ v, bracket v ^ q * |f v| ≤ B

theorem weighted (hf : Datum f C a L) (q : ℝ) : Weighted f q := by
  let k := ⌈q⌉₊
  refine ⟨C * polynomialPrice a k,mul_pos hf.amplitude (polynomialPrice_pos hf.decay _),fun v => ?_⟩
  rw [abs_of_pos (hf.density.pos v)]
  have hk := Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) (Nat.le_ceil q)
  rw [Real.rpow_natCast] at hk
  refine (mul_le_mul hk (slice_decay hf.slice k v) (hf.density.pos v).le
    (pow_pos (bracket_pos v) _).le).trans_eq ?_
  change bracket v ^ k * (C * polynomialPrice a k * (bracket v ^ k)⁻¹) = _
  field_simp [(bracket_pos v).ne']

def Comparable (b : Angular) (ν : ℝ) :=
  ∃ c C, 0 < c ∧ 0 < C ∧ ∀ θ ∈ Ioo (0:ℝ) π,
    c * |sin θ| ^ (-2-ν) ≤ b (cos θ) ∧ b (cos θ) ≤ C * |sin θ| ^ (-2-ν)

structure Criterion (b : Angular) (γ ν Λ : ℝ) : Prop where
  angular : Comparable b ν
  nonneg : 0 ≤ Λ
  gap : Fisher.SphereGap b Λ
  power : |γ| ≤ 2 * √Λ

theorem Criterion.square (h : Criterion b γ ν₀ Λ) : γ^2 ≤ 4*Λ := by
  have he := pow_le_pow_left₀ (abs_nonneg _) h.power 2
  rw [sq_abs,mul_pow,sq_sqrt h.nonneg] at he
  norm_num at he
  exact he

end ISV

end FengWangKac.Boltzmann
