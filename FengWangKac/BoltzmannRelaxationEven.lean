import FengWangKac.BoltzmannRelaxationOdd

/-! # The even part of a collision invariant satisfies the additive law in squared radius -/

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
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

def evenPart (h : Velocity → ℝ) (v : Velocity) := (h v + h (-v))/2 - h 0

def profile (h : Velocity → ℝ) (s : ℝ) := evenPart h (√s • (pole : Velocity))

theorem Invariant.even_orthogonal (hh : Invariant h) (hv : ⟪v,w⟫_ℝ = 0) :
    evenPart h (v+w) = evenPart h v + evenPart h w := by
  have hn : ⟪-v,-w⟫_ℝ = 0 := by rw [inner_neg_left,inner_neg_right,hv,neg_zero,neg_zero]
  simp only [evenPart,neg_add]
  linarith only [hh.orthogonal hv,hh.orthogonal hn]

theorem Invariant.profile_eq (hh : Invariant h) (v : Velocity) :
    profile h (‖v‖^2) = evenPart h v := by
  have he : ‖√(‖v‖^2) • (pole : Velocity)‖ = ‖v‖ := by
    rw [norm_smul,unit_norm,mul_one,sqrt_sq (norm_nonneg _),Real.norm_of_nonneg (norm_nonneg _)]
  rw [profile,evenPart,hh.radial he,evenPart]

theorem Invariant.profile_add (hh : Invariant h) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    profile h (s+t) = profile h s + profile h t := by
  let v := √s • (pole : Velocity)
  let w := √t • (equator : Velocity)
  have hv : ‖v‖^2 = s := by
    unfold v
    rw [norm_smul,unit_norm,mul_one,
      Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hs]
  have hw : ‖w‖^2 = t := by
    unfold w
    rw [norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt ht]
  have ho : ⟪v,w⟫_ℝ = 0 := by
    unfold v w
    rw [real_inner_smul_left,real_inner_smul_right]
    change √s * (√t * dot pole equator) = _
    rw [pole_equator,mul_zero,mul_zero]
  have he : ‖v+w‖^2 = s+t := by rw [norm_add_sq_real,ho,hv,hw]; ring
  exact (congrArg (profile h) he.symm).trans ((hh.profile_eq _).trans
    ((hh.even_orthogonal ho).trans (congrArg₂ (· + ·)
      ((hh.profile_eq v).symm.trans (congrArg _ hv)) ((hh.profile_eq w).symm.trans (congrArg _ hw)))))

end Relaxation

end FengWangKac.Boltzmann
