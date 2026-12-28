import FengWangKac.BoltzmannCoerciveTheorem
import FengWangKac.BoltzmannEntropyTangent
import FengWangKac.PreliminaryMoment

/-! # One-sided entropy, symmetric entropy and the nonnegative integrand -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem ell_int (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (hq : PositiveDensity g) :
    Integrable (fun v => ell (f v) (g v)) :=
  ((LongTime.entropy_int hp hf hq hg).sub hp.integrable).add hq.integrable

theorem ell_eq (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (hq : PositiveDensity g) :
    (∫ v, ell (f v) (g v)) = velocityEntropy f g := by
  have hi := LongTime.entropy_int hp hf hq hg
  unfold ell
  rw [integral_add (hi.sub' hp.integrable) hq.integrable,integral_sub hi hp.integrable,
    hp.mass,hq.mass,sub_add_cancel]
  rfl

theorem kl_nonneg (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (hq : PositiveDensity g) :
    0 ≤ velocityEntropy f g := by
  rw [← ell_eq hf hg hp hq]
  exact integral_nonneg fun v => ell_nonneg (hf.pos v).le (hg.pos v)

theorem kl_le (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (hq : PositiveDensity g) :
    velocityEntropy f g ≤ entropy f g := by
  refine (le_add_of_nonneg_right (kl_nonneg hg hf hq hp)).trans_eq ?_
  rw [← ell_eq hf hg hp hq,← ell_eq hg hf hq hp,← integral_add
    (ell_int hf hg hp hq) (ell_int hg hf hq hp),entropy]
  apply integral_congr_ae
  filter_upwards with v
  rw [density,contrast,ell,ell,log_div (hf.pos v).ne' (hg.pos v).ne',
    log_div (hg.pos v).ne' (hf.pos v).ne']
  ring

theorem l1_le (hf : TwoGaussians f c C a A) (hg : TwoGaussians g c C a A)
    (hp : PositiveDensity f) (hq : PositiveDensity g) :
    velocityL1 f g ≤ √(2 * velocityEntropy f g) :=
  velocity_pinsker_of_integrable hp hq (LongTime.entropy_int hp hf hq hg)

end HardRelaxation

end FengWangKac.Boltzmann
