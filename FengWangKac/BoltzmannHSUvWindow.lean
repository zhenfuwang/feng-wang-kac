import FengWangKac.BoltzmannHSUvTrial
import FengWangKac.BoltzmannPairLimitFull

/-! # Joint energy and angular truncation of entropy production -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
def windowScore (b : Angular) (γ : ℝ) (n : ℕ) (f : Velocity → ℝ) :=
  (1/2:ℝ) * ∫ p, product f f p * observable (window b γ (fraction n) n) (exactTest f n) p

theorem fraction_small (n : ℕ) : fraction n ∈ Ioc (0:ℝ) (π/2) :=
  ⟨(fraction_range n).1,(fraction_range n).2.trans (by linarith [Real.two_le_pi])⟩

theorem window_rate (hb : b.Folded) (hγ : VerySoft γ) (n : ℕ) :
    (window b γ (fraction n) n).pair.Bounded (frequencyBound b γ (fraction n)) :=
  Rate.bounded_of_le (trial_rate hb hγ n)
    ((cutoff b γ (fraction n)).slice_le measurableSet_Iic)

theorem window_le (b : Angular) (γ : ℝ) (n : ℕ) (x : Event) :
    window b γ (fraction n) n x ≤ full b γ x :=
  ((cutoff b γ (fraction n)).slice_le
    (measurableSet_Iic (a := (n:ℝ))) x).trans (cutoff_le _ _ _ _)

theorem window_limit (hb : b.Folded) (γ : ℝ) (hp : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂events, Tendsto
      (fun n => approximation (window b γ (fraction n) n) n f x) atTop
      (𝓝 (full b γ x * StrongLimit.physical f x)) := by
  filter_upwards [approximation_limit hb γ hp] with x hx
  obtain ⟨m,hm⟩ := exists_nat_ge (Boltzmann.energy (before x))
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have he := hm.trans (Nat.cast_le.mpr hn)
  simp only [approximation,window,Rate.below_eq,if_pos he]
  rfl

theorem window_saturation (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun n => windowScore b γ n (u t)) atTop
      (𝓝 (Viscosity.production b γ (u t)).toReal) := by
  have hh (n) := symmetric_integral (h.density t ht) (window_rate S.base.folded S.soft n) n
  obtain ⟨hi,he⟩ := physical_integral h ht
  have hd := window_limit S.base.folded γ (StrongLimit.positive h ht)
  rw [← he]
  refine Tendsto.congr' (Eventually.of_forall fun n => (hh n).2)
    (tendsto_integral_of_dominated_convergence _ (fun n => (hh n).1.aestronglyMeasurable)
      hi ?_ hd)
  intro n
  filter_upwards [approximation_bounds (StrongLimit.positive h ht) (window_le b γ n) n]
    with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

end FengWangKac.Boltzmann.Continuation.PairLimit
