import FengWangKac.BoltzmannHSUbgLimit

/-! # Optimal radial scale for an inverse-potential assumption -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

/-- The transition radius in the near/far comparison depends on the scattering angle. -/
def splitRadius (κ L s : ℝ) := L⁻¹ * s^(2/κ)
def splitExponent (A κ : ℝ) := 2-2*A/κ
def splitFactor (A κ L s : ℝ) := L^A * s^(splitExponent A κ - 1)
def splitPrice (A κ K : ℝ) := 3*K + 4*(K + (2:ℝ)^(2*A-κ)*K)

theorem splitRadius_pos (hL : 0 < L) (hs : 0 < s) (κ : ℝ) :
    0 < splitRadius κ L s := by unfold splitRadius; positivity

theorem splitFactor_pos (hL : 0 < L) (hs : 0 < s) (A κ : ℝ) :
    0 < splitFactor A κ L s := by unfold splitFactor; positivity

theorem splitPrice_nn (hK : 0 ≤ K) (A κ : ℝ) :
    0 ≤ splitPrice A κ K := by unfold splitPrice; positivity

theorem splitRadius_near (hL : 0 < L) (hs : 0 < s) (hκ : 0 < κ) (A K : ℝ) :
    (splitRadius κ L s)^(κ-A) * (K*L^κ) = K * L^A * s^(splitExponent A κ) := by
  have he : 2/κ * (κ-A) = splitExponent A κ := by
    unfold splitExponent
    field_simp
  rw [splitRadius,Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow hL.le,← Real.rpow_neg hL.le,← Real.rpow_mul hs.le,he]
  have hh : L^(-(κ-A)) * L^κ = L^A := by
    rw [← Real.rpow_add hL]
    ring_nf
  rw [← hh]
  ring

theorem splitRadius_far (hL : 0 < L) (hs : 0 < s) (hκ : 0 < κ) (A K : ℝ) :
    (splitRadius κ L s/2)^(κ-2*A) * (K*L^κ) =
      (2:ℝ)^(2*A-κ) * K * (splitFactor A κ L s)^2 := by
  have hd := splitRadius_pos hL hs κ
  have he : splitExponent (2*A) κ = (splitExponent A κ - 1) * (2:ℝ) := by
    unfold splitExponent
    ring
  have hh : L^(2*A) = (L^A)^2 := by rw [mul_comm,Real.rpow_mul hL.le,Real.rpow_two]
  rw [Real.div_rpow hd.le (by norm_num : (0:ℝ) ≤ 2),div_mul_eq_mul_div,splitRadius_near hL hs hκ,
    div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    show -(κ-2*A) = 2*A-κ by ring,he,hh,Real.rpow_mul hs.le,Real.rpow_two,splitFactor]
  ring

theorem split_combine (hL : 0 < L) (hs : 0 < s) (hκ : 0 < κ) (A K : ℝ) :
    3*((splitRadius κ L s)^(κ-A) * (K*L^κ)) +
      4*(splitFactor A κ L s*K + (splitFactor A κ L s)⁻¹*
        ((splitRadius κ L s/2)^(κ-2*A) * (K*L^κ)))*s =
      splitPrice A κ K * L^A * s^(splitExponent A κ) := by
  have hd := splitFactor_pos hL hs A κ
  have he : splitFactor A κ L s * s = L^A * s^(splitExponent A κ) := by
    rw [splitFactor,mul_assoc,← Real.rpow_add_one hs.ne',sub_add_cancel]
  rw [splitRadius_near hL hs hκ,splitRadius_far hL hs hκ,splitPrice]
  have hh : (splitFactor A κ L s)⁻¹*((2:ℝ)^(2*A-κ)*K*splitFactor A κ L s^2) =
      (2:ℝ)^(2*A-κ)*K*splitFactor A κ L s := by
    field_simp
  rw [hh]
  linear_combination (4*K+4*(2:ℝ)^(2*A-κ)*K)*he

theorem bend_potential (H : S.Limit φ u) (ht : 0 ≤ t)
    (hA : A = -γ-2) (hκ : 0 < κ) (he : A ≤ κ) (hu : κ ≤ 2*A)
    (hL : 0 < L) (hI : Fisher.information f ≤ K)
    (hp : Expected volume (potential (-2-κ) (u t) w) (K*L^κ))
    (hs : FoldAngle s) :
    Expected (spinLaw γ) (bend (u t) w s)
      (splitPrice A κ K * L^A * s^(splitExponent A κ)) := by
  have hρ := splitRadius_pos hL hs.1 κ
  have hΛ := splitFactor_pos hL hs.1 A κ
  have hi := bend_split H ht hp (by linarith) (by linarith) hρ hs hΛ
  rw [show γ-(-2-κ) = κ-A by linarith,show 2*γ+2-(-2-κ) = κ-2*A by linarith] at hi
  rw [← split_combine hL hs.1 hκ]
  refine hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by norm_num)) hs.1.le))
  exact mul_le_mul_of_nonneg_left hI hΛ.le

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
