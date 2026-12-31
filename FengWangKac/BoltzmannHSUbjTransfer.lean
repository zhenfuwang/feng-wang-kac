import FengWangKac.BoltzmannHSUbjDraw

/-! # Trading a speed truncation for a Fisher error in the Kato comparison -/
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

def smoothingCost (b : Angular) (γ ρ : ℝ) (m : ℕ) :=
  boundedRate b γ m + farError γ ρ / fraction m * moment b

def discardedCost (b : Angular) (γ ρ : ℝ) := 4 * ρ^(γ+3) * moment b

theorem discardedCost_nn (hb : FirstMoment b) (hρ : 0 < ρ) (γ : ℝ) :
    0 ≤ discardedCost b γ ρ :=
  mul_nonneg (by positivity) hb.nonneg

theorem FarTurns.row_le (ht : FarTurns b γ f ρ B)
    (hg : LogSlice g c C a A L) (hf : Density f) (ha : UnitTest ψ)
    (hb : FirstMoment b) (hγ : VerySoft γ) (hρ : 0 < ρ) (w : Velocity) (m : ℕ) :
    ‖row (approximate b γ m) f ψ w‖ ≤ B + smoothingCost b γ ρ m * velocityL1 f g +
      discardedCost b γ ρ * slopePrice g w := by
  have hl := row_lipschitz (approximate_bounded hb.folded hγ m) ha hf (density_slice hg) w
  have hh := ht.row_charge hg hf ha hb hγ hρ w m
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add hl hh).trans_eq (by unfold smoothingCost discardedCost boundedRate; ring))

theorem transfer_with_slope (hg : LogSlice g c C a A L) (hi : Fisher.information g ≤ K)
    (hf : Density f) (hk : InverseBound f K) (hK : 0 ≤ K)
    (hh : Density h) (hj : FisherBound h I) (hM : 0 ≤ M)
    (ht : ∀ w, ‖row W f ψ w‖ ≤ B + M * slopePrice g w) :
    transfer W f h ψ ≤ B * velocityL1 f h + M * (1+K)^2 * (1+I^2) := by
  have hf' := slopePrice_average hg hi hf hk hK
  have hh' := slopePrice_average hg hi hh (inverse_rough hh hj) (sq_nonneg _)
  have hu := ((hf'.add hh').scale hM)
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
    linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hM (slopePrice_nn g w))]
  simp only [Pi.add_apply]
  rw [integral_add hd hu.integrable,integral_const_mul,velocityL1]
  refine add_le_add le_rfl (hu.le.trans ?_)
  rw [mul_assoc M]
  refine mul_le_mul_of_nonneg_left ?_ hM
  nlinarith only [hK,sq_nonneg K,mul_nonneg hK (sq_nonneg I),
    mul_nonneg (sq_nonneg K) (sq_nonneg I)]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
