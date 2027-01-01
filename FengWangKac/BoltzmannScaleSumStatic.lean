import FengWangKac.BoltzmannScaleSumSum

/-! # A weighted endpoint estimate for all finite families of balls -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

def family (f : Velocity → ℝ) (j ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :=
  ∑ i ∈ Finset.range n, tested f j ν₀ (X₀ i) i v

theorem family_int (hf : Integrable f) (j ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) :
    Integrable (family f j ν₀ X₀ n) :=
  integrable_finset_sum _ fun _ _ =>
    ((hf.indicator measurableSet_closedBall).const_mul _).const_mul _

theorem family_nn (hf : ∀ v, 0 ≤ f v) (j ν₀ : ℝ) (X₀ : ℕ → Velocity) (n : ℕ) (v : Velocity) :
    0 ≤ family f j ν₀ X₀ n v := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hx := bracket_pos (X₀ i)
  have hr := radius_pos i
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => hf _) v))

def coeff (p : ℝ) (k : ℕ) := (2:ℝ)^p * 3^k / (3 * slack p)

theorem coeff_pos (hu : 2*p < 3) (k : ℕ) : 0 < coeff p k :=
  div_pos (by positivity) (mul_pos (by norm_num) (slack_pos hu))

theorem static (hf : LogSlice f c C a A L) (hn : 0 < ν₀)
    (hp : 2+ν₀ < 2*p) (hu : 2*p < 3) (hk : j*3 ≤ k) (hK : 0 ≤ K)
    (hc : ∀ x, ∃ g, Cutoff g x K) (hm : Expected volume (Relaxation.weight k f) M)
    (hs : Expected volume (ScorePower.target k ν₀ f) B)
    (X₀ : ℕ → Velocity) (n : ℕ) :
    Expected volume (family f j ν₀ X₀ n)
      (coeff p k * (remainder K p ν₀ * M + 3*price p ν₀ * B)) := by
  choose g hg using fun i => hc (X₀ i)
  have hd := Expected.sum (u := fun i => drift f (g i) (X₀ i) j p ν₀ i)
    (b := fun _ => 0) (Finset.range n) fun i _ =>
      drift_zero (hg i) hf (by linarith) j ν₀ i
  have h₁ := remainder_nn hK hp
  have h₂ := price_pos hn hp hu
  have h₃ := slack_pos hu
  have h₄ := (hm.scale h₁).add (hs.scale (by positivity : 0 ≤ 3*price p ν₀))
  have h₅ := (hd.add (h₄.scale (by positivity : 0 ≤ (3:ℝ)^k))).scale
    (by positivity : 0 ≤ (2:ℝ)^p/(3*slack p))
  refine (h₅.mono ?_ (family_nn (fun v => (hf.density.pos v).le) j ν₀ X₀ n) ?_).trans ?_
  · unfold family tested
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul
      (measurable_const.mul (hf.continuous.measurable.indicator measurableSet_closedBall))
  · intro v
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact all_bounds hf hn hp hu hk hK g hg n v
  simp only [Finset.sum_const_zero,zero_add,coeff]
  exact le_of_eq (by ring)

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
