import FengWangKac.BoltzmannSharpTransferRow

/-! # Averaging the localized error against Fisher-controlled component laws -/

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
open Continuation.PairLimit
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

def constant (K R M : ℝ) := (K+(R+R)+(K+(M+R))) * (2*Morrey.price (-2))

theorem constant_nn (hK : 0 ≤ K) (hR : 0 ≤ R) (hM : 0 ≤ M) : 0 ≤ constant K R M := by
  have := Morrey.price_nonneg (-2)
  unfold constant
  positivity

theorem transfer_estimate (hg : LogSlice g c C a A L) (hi : Fisher.information g ≤ K)
    (hc : Expected volume (fun w => g w^3) R)
    (hf : Density f) (hc' : Expected volume (fun w => f w^3) R)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hh : Density h) (hj : Expected volume (fun w => h w^3) (M*(1+I^2)^3)) (hP : 0 ≤ D₂)
    (ht : ∀ w, ‖row W f ψ w‖ ≤ B + D₂ * fee ρ g w) :
    transfer W f h ψ ≤ B * velocityL1 f h + D₂ * (ρ*constant K R M) * (1+I^2) := by
  have hf' := average hg hi hc hf one_pos (M := R) (by simpa using hc') hρ
  have hh' := average hg hi hc hh (by positivity : 0 < 1+I^2) hj hρ
  have hu := ((hf'.add hh').scale hP)
  have hd := (density_difference hf hh).integrable.const_mul B
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,transfer]
  refine (norm_integral_le_of_norm_le (hd.add hu.integrable) (ae_of_all _ fun w => ?_)).trans ?_
  · dsimp only [Pi.add_apply]
    rw [norm_mul,Real.norm_eq_abs (f w-h w),mul_comm]
    refine (mul_le_mul_of_nonneg_right (ht w) (abs_nonneg _)).trans ?_
    have h := (abs_sub (f w) (h w)).trans_eq
      (show |f w| + |h w| = f w + h w by rw [abs_of_nonneg (hf.nonneg _),
        abs_of_nonneg (hh.nonneg _)])
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hP (fee_nn ρ g w))]
  simp only [Pi.add_apply]
  rw [integral_add hd hu.integrable,integral_const_mul,velocityL1]
  refine add_le_add le_rfl (hu.le.trans ?_)
  have he := mul_nonneg hP (mul_nonneg (sq_nonneg I) (mul_nonneg hρ.le
    (mul_nonneg (show 0 ≤ K+(R+R) by positivity) (Morrey.price_nonneg (-2)))))
  unfold constant
  linarith only [he]

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
