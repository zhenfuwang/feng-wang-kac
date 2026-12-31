import FengWangKac.BoltzmannHSUatDerivative

/-! # Smooth truncations of the positive part with one-sided support -/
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
def ramp (τ₀ x : ℝ) := min 1 (max 0 (x/τ₀))

def posPart (τ₀ : ℝ) := primitive (ramp τ₀)

theorem ramp_cont (τ₀ : ℝ) : Continuous (ramp τ₀) := by unfold ramp; fun_prop

theorem ramp_range (τ₀ x : ℝ) : ramp τ₀ x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem ramp_zero (hl : 0 < τ₀) (hx : x ≤ 0) : ramp τ₀ x = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg hx hl.le),min_eq_right zero_le_one]

theorem ramp_one (hl : 0 < τ₀) (hx : τ₀ ≤ x) : ramp τ₀ x = 1 :=
  min_eq_left (((le_div_iff₀ hl).mpr (by simpa using hx)).trans (le_max_right _ _))

theorem ramp_lip (hl : 0 < τ₀) (x y : ℝ) :
    |ramp τ₀ x - ramp τ₀ y| ≤ τ₀⁻¹ * |x-y| := by
  have hn : 0 ≤ τ₀⁻¹ * |x-y| := by positivity
  unfold ramp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hn) ?_)
  rw [← sub_div,abs_div,abs_of_pos hl,div_eq_mul_inv,mul_comm]

theorem posPart_cont (τ₀ : ℝ) : Continuous (posPart τ₀) :=
  primitive_continuous (ramp_cont τ₀)

theorem posPart_deriv (τ₀ x : ℝ) : HasDerivAt (posPart τ₀) (ramp τ₀ x) x :=
  intervalIntegral.integral_hasDerivAt_right ((ramp_cont τ₀).intervalIntegrable 0 x)
    (ramp_cont τ₀).stronglyMeasurable.stronglyMeasurableAtFilter
    (ramp_cont τ₀).continuousAt

theorem posPart_zero (hl : 0 < τ₀) (hx : x ≤ 0) : posPart τ₀ x = 0 := by
  unfold posPart primitive
  rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hx]
  have he : (∫ y in Ioc x 0, ramp τ₀ y) = ∫ _ in Ioc x 0, (0:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc (fun y hy => ramp_zero hl hy.2)
  rw [he]
  simp

theorem posPart_nonneg (hl : 0 < τ₀) (x : ℝ) : 0 ≤ posPart τ₀ x := by
  rcases le_total x 0 with hx|hx
  · exact (posPart_zero hl hx).ge
  exact intervalIntegral.integral_nonneg_of_forall hx fun _ => (ramp_range _ _).1

theorem posPart_upper (hl : 0 < τ₀) (x : ℝ) : posPart τ₀ x ≤ max 0 x := by
  rcases le_total x 0 with hx|hx
  · rw [posPart_zero hl hx,max_eq_left hx]
  rw [max_eq_right hx]
  exact (intervalIntegral.integral_mono hx ((ramp_cont τ₀).intervalIntegrable 0 x)
    (intervalIntegrable_const (c := (1:ℝ))) (fun _ => (ramp_range _ _).2)).trans_eq (by simp)

theorem posPart_lower (hl : 0 < τ₀) (x : ℝ) : max 0 x - τ₀ ≤ posPart τ₀ x := by
  rcases le_total x τ₀ with hx|hx
  · exact (sub_nonpos.mpr (max_le hl.le hx)).trans (posPart_nonneg hl x)
  rw [max_eq_right (hl.le.trans hx)]
  have h : (∫ y in τ₀..x, ramp τ₀ y) = x-τ₀ := by
    rw [intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (1:ℝ))
        (fun y hy => ramp_one hl hy.1.le),← intervalIntegral.integral_of_le hx]
    simp
  rw [← h]
  exact intervalIntegral.integral_mono_interval hl.le hx le_rfl
    (ae_of_all _ fun _ => (ramp_range _ _).1) ((ramp_cont _).intervalIntegrable _ _)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
