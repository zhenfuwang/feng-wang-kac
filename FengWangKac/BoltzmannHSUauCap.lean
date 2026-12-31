import FengWangKac.BoltzmannHSUauRamp

/-! # Capping the reference density before comparison -/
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
def clipped (M x : ℝ) := x - posPart M (x-M)

def gate (M x : ℝ) := 1 - ramp M (x-M)

theorem gate_range (M x : ℝ) : gate M x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (ramp_range _ _).2,sub_le_self _ (ramp_range _ _).1⟩

theorem gate_cont (M : ℝ) : Continuous (gate M) :=
  continuous_const.sub ((ramp_cont M).comp (continuous_id.sub continuous_const))

theorem gate_lip (hM : 0 < M) (x y : ℝ) :
    |gate M x - gate M y| ≤ M⁻¹ * |x-y| := by
  rw [gate,gate,sub_sub_sub_cancel_left]
  simpa only [sub_sub_sub_cancel_right,abs_sub_comm y x] using ramp_lip hM (y-M) (x-M)

theorem clipped_cont (M : ℝ) : Continuous (clipped M) :=
  continuous_id.sub ((posPart_cont M).comp (continuous_id.sub continuous_const))

theorem clipped_deriv (M x : ℝ) : HasDerivAt (clipped M) (gate M x) x := by
  have h := (hasDerivAt_id' x).sub
    ((posPart_deriv M (x-M)).comp x ((hasDerivAt_id' x).sub_const M))
  simpa only [mul_one,gate,clipped,Function.comp_def] using h

theorem clipped_lip (M x y : ℝ) :
    |clipped M x - clipped M y| ≤ |x-y| := by
  have h := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (clipped_deriv M z).hasDerivWithinAt)
    (fun z _ => (Real.norm_of_nonneg (gate_range M z).1).le.trans (gate_range M z).2)
    (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem clipped_le (hM : 0 < M) (x : ℝ) : clipped M x ≤ x :=
  sub_le_self _ (posPart_nonneg hM _)

theorem clipped_max (hM : 0 < M) (x : ℝ) : clipped M x ≤ 2*M := by
  unfold clipped
  linarith only [posPart_lower hM (x-M),le_max_right 0 (x-M)]

theorem clipped_eq (hM : 0 < M) (hx : x ≤ M) : clipped M x = x := by
  rw [clipped,posPart_zero hM (sub_nonpos.mpr hx),sub_zero]

theorem gate_eq (hM : 0 < M) (hx : x ≤ M) : gate M x = 1 := by
  rw [gate,ramp_zero hM (sub_nonpos.mpr hx),sub_zero]

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
