import FengWangKac.BoltzmannHSUayDeficit

/-! # Pointwise costs of the two regularizations and of testing after convolution -/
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

def regularization (M τ x : ℝ) := min τ x + (x - clipped M x)

theorem regularization_cont (M τ : ℝ) : Continuous (regularization M τ) :=
  (continuous_const.min continuous_id).add (continuous_id.sub (clipped_cont M))

theorem regularization_range (hM : 0 < M) (hl : 0 < τ) (hx : 0 ≤ x) :
    regularization M τ x ∈ Icc 0 (2*x) := by
  refine ⟨add_nonneg (le_min hl.le hx) (sub_nonneg.mpr (clipped_le hM x)),?_⟩
  unfold regularization clipped
  have hi := (posPart_upper hM (x-M)).trans (max_le hx (sub_le_self _ hM.le))
  linarith only [min_le_right τ x,hi]

theorem max_move (x y z : ℝ) :
    |max 0 (x-y)-max 0 (x-z)| ≤ |z-y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,sub_sub_sub_cancel_left,max_eq_right (abs_nonneg _)]

theorem clip_move (hM : 0 < M) (x z : ℝ) :
    max 0 (x-z) - max 0 (clipped M x-z) ≤ x-clipped M x := by
  refine (le_abs_self _).trans ((abs_max_sub_max_le_max _ _ _ _).trans ?_)
  have hn := sub_nonneg.mpr (clipped_le hM x)
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,abs_of_nonneg hn,max_eq_right hn]

theorem penalty_error_self (hM : 0 < M) (hl : 0 < τ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    |penalty M τ x z - max 0 (x-z)| ≤ regularization M τ x := by
  have hh : penalty M τ x z ≤ max 0 (x-z) :=
    (posPart_upper hl _).trans (max_le_max le_rfl (sub_le_sub (clipped_le hM x) le_rfl))
  rw [abs_of_nonpos (sub_nonpos.mpr hh),neg_sub,regularization]
  have hi : max 0 (clipped M x-z) - penalty M τ x z ≤ min τ x := by
    refine le_min ?_ ((sub_le_self _ (penalty_nonneg hl M x z)).trans
      (max_le hx ((sub_le_self _ hz).trans (clipped_le hM x))))
    unfold penalty
    linarith only [posPart_lower hl (clipped M x-z)]
  linarith only [hi,clip_move hM x z]

theorem penalty_error (hM : 0 < M) (hl : 0 < τ) (hx : 0 ≤ x) (y : ℝ) (hz : 0 ≤ z) :
    |penalty M τ x z - max 0 (x-y)| ≤ regularization M τ x + |z-y| := by
  refine (abs_sub_le _ (max 0 (x-z)) _).trans (add_le_add
    (penalty_error_self hM hl hx hz) ?_)
  rw [abs_sub_comm]
  exact max_move x y z

theorem active_error (hM : 0 < M) (hl : 0 < τ) (hx : 0 ≤ x) (y : ℝ) (hz : 0 ≤ z) :
    max 0 (x-y) - active M τ x z * (x-z) ≤ regularization M τ x + |z-y| := by
  have h₀ := (le_abs_self _).trans (max_move x y z)
  have h₁ := clip_move hM x z
  have h₂ : max 0 (clipped M x-z) - active M τ x z * (x-z) ≤ min τ x := by
    rcases le_total (clipped M x) z with h|h
    · rw [max_eq_left (sub_nonpos.mpr h),active_zero hl h,zero_mul,sub_zero]
      exact le_min hl.le hx
    have hu := h.trans (clipped_le hM x)
    have hn := mul_nonneg (active_range M τ x z).1 (sub_nonneg.mpr hu)
    rw [max_eq_right (sub_nonneg.mpr h)]
    refine le_min ?_ (by linarith only [hn,hz,clipped_le hM x])
    rcases le_total (clipped M x-z) τ with ht|ht
    · linarith only [ht,hn]
    rw [active,ramp_one hl ht,one_mul]
    linarith only [clipped_le hM x,hl]
  unfold regularization
  linarith only [h₀,h₁,h₂]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
