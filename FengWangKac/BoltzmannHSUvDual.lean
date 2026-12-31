import FengWangKac.BoltzmannHSUvMask
import FengWangKac.BoltzmannPairLimitKernel

/-! # Identifying dual rewards with physical entropy production -/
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
open Viscosity.StrongLimit

theorem exactTest_test (hf : Measurable f) (n : ℕ) :
    Test (exactTest f n) n :=
  ⟨exactTest_meas hf n,Nat.cast_nonneg _,exactTest_bound _ _⟩


theorem quarter_integral {P : Event → ℝ} (hi : Integrable P W.law) :
    Integrable (fun x => W x * ((1/4:ℝ) * (P x + P (reversal x)))) events ∧
    (∫ x, W x * ((1/4:ℝ) * (P x + P (reversal x))) ∂events) =
      (1/2:ℝ) * ∫ x, P x ∂W.law := by
  have hj : Integrable (fun x => P (reversal x)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hi
  let R := fun x => (1/4:ℝ) * (P x + P (reversal x))
  have hu : Integrable R W.law := (hi.add hj).const_mul _
  have hr : Integrable (fun x => W x * R x) events := W.pair.law_integrable.mp hu
  have h₁ : (∫ x, P (reversal x) ∂W.law) = ∫ x, P x ∂W.law :=
    W.reverse_preserving.integral_comp' P
  have h₃ : (∫ x, R x ∂W.law) = ∫ x, W x * R x ∂events := W.pair.law_integral R
  refine ⟨hr,h₃.symm.trans ?_⟩
  unfold R
  rw [integral_const_mul,integral_add hi hj,h₁]
  ring


theorem payoff_int' (ht : Test H M) (hk : W.pair.Bounded K) {F : Pair → ℝ} (hf : Integrable F) :
    Integrable (payoff W.pair H F) W.law := by
  have hh := payoff_int hk hf ht.measurable ht.bound
  exact hh

theorem reward_formula (ht : Test H M) (hk : W.pair.Bounded K) {F : Pair → ℝ} (hf : Integrable F) :
    (∫ x, payoff W.pair H F x ∂W.law) = ∫ p, F p * observable W H p := by
  have hh := ht.payoff hk hf
  unfold observable
  exact hh

theorem symmetric_integral (hf : Density f) (hk : W.pair.Bounded K) (n : ℕ) :
    Integrable (fun x => W x * symmetricPayoff W (exactTest f n) f x) events ∧
    (∫ x, W x * symmetricPayoff W (exactTest f n) f x ∂events) =
      (1/2:ℝ) * ∫ p, product f f p * observable W (exactTest f n) p := by
  have ht := exactTest_test hf.measurable n
  let P := payoff W.pair (exactTest f n) (product f f)
  have hi : Integrable P W.law :=
    payoff_int' ht hk hf.pair_int

  have h₂ : (∫ x, P x ∂W.law) = ∫ p, product f f p * observable W (exactTest f n) p :=
    reward_formula ht hk hf.pair_int
  exact ⟨(quarter_integral hi).1,(quarter_integral hi).2.trans (congrArg ((1/2:ℝ) * ·) h₂)⟩

theorem products_positive (hp : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂events, 0 < f (before x).1 ∧ 0 < f (before x).2 := by
  have ht : Measure.QuasiMeasurePreserving (fun x : Event => (before x).1) events volume :=
    Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
  filter_upwards [ht.ae hp,exchange_preserving.quasiMeasurePreserving.ae (ht.ae hp)]
    with x hx hx'
  exact ⟨hx,hx'⟩

theorem physical_eq (hp : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂events, 0 < product f f (before x) ∧ 0 < product f f (after x) ∧
      physical f x = 1/4 * LongTime.dissipationDensity f x := by
  have hh := products_positive hp
  filter_upwards [hh,reversal_preserving.quasiMeasurePreserving.ae hh] with x ha hb
  have he := paired_eq f (reversal x) hb.1 hb.2
  rw [before_reverse] at hb he
  refine ⟨mul_pos ha.1 ha.2,mul_pos hb.1 hb.2,?_⟩
  rw [physical,paired_eq f x ha.1 ha.2,he,
    Viscosity.difference,Viscosity.difference,before_reverse,after_reverse,LongTime.dissipationDensity]
  ring

def approximation (W : Rate) (n : ℕ) (f : Velocity → ℝ) (x : Event) :=
  W x * symmetricPayoff W (exactTest f n) f x

theorem approximation_bounds (hp : ∀ᵐ v ∂volume, 0 < f v) (hW : ∀ x, W x ≤ full b γ x)
    (n : ℕ) :
    ∀ᵐ x ∂events, 0 ≤ approximation W n f x ∧
      approximation W n f x ≤ full b γ x * physical f x := by
  filter_upwards [physical_eq hp] with x hx
  obtain ⟨hv,hw,he⟩ := hx
  have hn := symmetric_nonneg W hv hw n
  refine ⟨mul_nonneg (W.nonneg _) hn,mul_le_mul (hW x) ?_ hn ((full b γ).nonneg _)⟩
  rcases le_or_gt |signedLog f x| (n:ℝ) with h|h
  · rw [symmetric_exact W hv hw h,he]
  obtain ⟨m,hm⟩ := exists_nat_ge |signedLog f x|
  rw [symmetric_zero W h,he,← symmetric_exact W hv hw hm]
  exact symmetric_nonneg W hv hw m

end FengWangKac.Boltzmann.Continuation.PairLimit
