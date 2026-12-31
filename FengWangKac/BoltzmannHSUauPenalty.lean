import FengWangKac.BoltzmannHSUauCap

/-! # Comparison penalty and its velocity and density derivatives -/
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
def penalty (M τ x y : ℝ) := posPart τ (clipped M x - y)

def active (M τ x y : ℝ) := ramp τ (clipped M x - y)

def sensitivity (M τ x y : ℝ) := active M τ x y * gate M x

theorem penalty_cont (M τ : ℝ) : Continuous (Function.uncurry (penalty M τ)) :=
  (posPart_cont τ).comp (((clipped_cont M).comp continuous_fst).sub continuous_snd)

theorem active_cont (M τ : ℝ) : Continuous (Function.uncurry (active M τ)) :=
  (ramp_cont τ).comp (((clipped_cont M).comp continuous_fst).sub continuous_snd)

theorem sensitivity_cont (M τ : ℝ) : Continuous (Function.uncurry (sensitivity M τ)) :=
  (active_cont M τ).mul ((gate_cont M).comp continuous_fst)

theorem active_slice (M τ x : ℝ) : Continuous (active M τ x) :=
  (active_cont M τ).comp (continuous_const.prodMk continuous_id)

theorem sensitivity_slice (M τ x : ℝ) : Continuous (sensitivity M τ x) :=
  (sensitivity_cont M τ).comp (continuous_const.prodMk continuous_id)

theorem penalty_right (M τ x y : ℝ) :
    HasDerivAt (penalty M τ x) (-(active M τ x y)) y := by
  have h := (posPart_deriv τ (clipped M x-y)).comp y
    ((hasDerivAt_id' y).const_sub (clipped M x))
  simpa only [mul_neg,mul_one,active,penalty,Function.comp_def] using h

theorem penalty_left (M τ x y : ℝ) :
    HasDerivAt (fun z => penalty M τ z y) (sensitivity M τ x y) x :=
  (posPart_deriv τ (clipped M x-y)).comp x ((clipped_deriv M x).sub_const y)

theorem penalty_nonneg (hl : 0 < τ) (M x y : ℝ) : 0 ≤ penalty M τ x y :=
  posPart_nonneg hl _

theorem penalty_le (hM : 0 < M) (hl : 0 < τ) (x : ℝ) (hy : 0 ≤ y) :
    penalty M τ x y ≤ max 0 x :=
  (posPart_upper hl _).trans (max_le_max le_rfl ((sub_le_self _ hy).trans (clipped_le hM x)))

theorem active_range (M τ x y : ℝ) : active M τ x y ∈ Icc (0:ℝ) 1 := ramp_range _ _

theorem sensitivity_range (M τ x y : ℝ) : sensitivity M τ x y ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (active_range _ _ _ _).1 (gate_range _ _).1,
   mul_le_one₀ (active_range _ _ _ _).2 (gate_range _ _).1 (gate_range _ _).2⟩

theorem active_zero (hl : 0 < τ) (h : clipped M x ≤ y) : active M τ x y = 0 :=
  ramp_zero hl (sub_nonpos.mpr h)

theorem active_low (hM : 0 < M) (hl : 0 < τ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    active M τ x y * y ≤ x ∧ active M τ x y * y ≤ 2*M := by
  rcases le_total (clipped M x) y with h|h
  · rw [active_zero hl h,zero_mul]
    exact ⟨hx,by positivity⟩
  have h' := (mul_le_of_le_one_left hy (active_range M τ x y).2).trans h
  exact ⟨h'.trans (clipped_le hM _),h'.trans (clipped_max hM _)⟩

theorem active_bound (hM : 0 < M) (hl : 0 < τ) (x : ℝ) (hy : 0 ≤ y) :
    active M τ x y ≤ τ⁻¹ * |x| := by
  have h : active M τ 0 y = 0 := active_zero hl ((clipped_le hM 0).trans hy)
  have hr : |active M τ x y - active M τ 0 y| ≤ τ⁻¹ * |x| :=
    (ramp_lip hl _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [sub_sub_sub_cancel_right,sub_zero] using clipped_lip M x 0)
      (by positivity))
  rwa [h,sub_zero,abs_of_nonneg (active_range _ _ _ _).1] at hr

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
