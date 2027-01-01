import FengWangKac.BoltzmannArrivalMass

/-! # Truncated inverse powers from local mass and the global Hardy bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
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
open Continuation.PairLimit
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

theorem rim_split (hf : Density f) (hp : Expected volume (potential (-2) f w) I)
    (hq : q ≤ -2) (hr : 0 < r) (hR : 0 < R) (hm : Morrey.mass w R f ≤ M) :
    Expected volume (rimPower q r f w) (R^(q-(-2))*I + r^q*M) := by
  have hl : Expected volume (Morrey.localPart w R f) M :=
    ⟨hf.integrable.indicator measurableSet_closedBall,hm⟩
  have hi := (hp.scale (Real.rpow_nonneg hR.le (q-(-2)))).add
    ((expectedReflection hl w).scale (Real.rpow_nonneg hr.le q))
  refine hi.mono (rimPower_meas hf.measurable w q r) (fun _ => rimPower_nn hf _ _ _ _) ?_
  intro z
  have h₁ := hf.nonneg (w-z)
  have h₂ : 0 ≤ potential (-2) f w z :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h₁
  have h₃ : 0 ≤ Morrey.localPart w R f (w-z) :=
    indicator_nonneg (fun v _ => hf.nonneg v) _
  rcases le_total R ‖z‖ with hx|hx
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) h₃)
    have ht := rim_power hq hR (norm_nonneg z) h₁
    rw [rim,if_pos hx] at ht
    unfold rimPower rim
    split
    · exact ht
    exact mul_nonneg (by positivity) h₂
  refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) h₂) ?_
  have hz : w-z ∈ Metric.closedBall w R := by
    rwa [Metric.mem_closedBall,dist_eq_norm,show w-z-w = -z by abel,norm_neg]
  rw [Morrey.localPart,indicator_of_mem hz,rimPower,rim]
  split
  · rename_i hh
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hr hh (by linarith : q ≤ 0)) h₁
  positivity

theorem rim_bound (hf : Density f) (hp : Expected volume (potential (-2) f w) I)
    (ha : 0 < A) (he : γ+2 = -A) (hr : 0 < r) (hL : 0 < L)
    (hm : Morrey.mass w (L*r) f ≤ ε*r^2) :
    Expected volume (rimPower (2*γ+2) r f w) ((r^(-A))^2 * (L^(-2*A)*I+ε)) := by
  refine (rim_split hf hp (by linarith : 2*γ+2 ≤ -2) hr (mul_pos hL hr) hm).trans ?_
  rw [show 2*γ+2-(-2) = -2*A by linarith,Real.mul_rpow hL.le hr.le,
    show 2*γ+2 = -2*A+(-2) by linarith,Real.rpow_add hr,Real.rpow_neg hr.le,
    Real.rpow_two,show -2*A = -A*2 by ring,Real.rpow_mul hr.le,Real.rpow_two]
  have h₀ : r^2 ≠ 0 := by positivity
  field_simp
  exact le_of_eq (by ring)

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
