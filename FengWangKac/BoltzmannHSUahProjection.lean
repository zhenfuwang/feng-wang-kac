import FengWangKac.BoltzmannHSUahCharge

/-! # Integrating the absolute collision variation against the temporal score -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



variable {H J₁ U₁ V₁ Y Z₁ Y₀ Z₀ d₁ Φ Ψ : ℝ → ℝ} {r₀ : ℝ}

open Appendix.Regularized
variable {P₀ P₁ : Event → ℝ} {P₂ : Velocity → Prop} {seq : ℕ → Velocity → ℝ}

def clipped (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (n : ℕ) (x : Event) :=
  scoreClip b γ f n (before x).1 * difference f x

theorem clipped_expected (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t))) (n : ℕ) :
    Expected (full b γ).law (clipped b γ (u t) n) (rowEnergy b γ (u t)) := by
  have hf := H.density t ht
  have hh : Integrable (clipped b γ (u t) n) (full b γ).law :=
    (H.difference_integrable ht).bdd_mul
      ((clip_meas b γ hf.measurable n).comp measurable_fst.fst).aestronglyMeasurable
      ⟨n,fun x => clip_bound b γ (u t) n _⟩
  have hj := (integral_nested hh).symm
  have hk := nested_int hh
  unfold clipped at hj hk
  simp only [funext (nested_test _ _ _)] at hj hk
  exact ⟨hh,hj.trans_le (integral_mono hk hi (clip_rate hf b γ n))⟩

theorem clipped_abs_bound (hf : Density f) (b : Angular) (γ : ℝ) (n : ℕ) (x : Event) :
    |clipped b γ f n x| ≤ clipped b γ f n x +
      (4 * √(1+rowEnergy b γ f)) * (effort f x * testRate (flux b γ f) f (before x).1) := by
  have hn := (clip_le b γ f n (before x).1).1
  have hh := mul_le_mul_of_nonneg_left (event_loss hf.nonneg x) hn
  have he := mul_le_mul_of_nonneg_right (clip_price hf b γ n (before x).1) (effort_nn f x)
  unfold clipped
  apply abs_le.mpr
  have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
    (Real.sqrt_nonneg (1+rowEnergy b γ f)))
      (mul_nonneg (effort_nn f x) (testRate_nn (flux b γ f) f (before x).1))
  constructor <;> linarith only [hh,he,hp]

def projectionCost (L E : ℝ) := E + (4 * √(1+E)) * L

theorem product_control (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t))) :
    Expected (full b γ).law (fun x => |productTerm b γ (u t) x|)
      (projectionCost (budget b γ f) (rowEnergy b γ (u t))) := by
  have hf := H.density t ht
  have hq := flux_meas b γ hf.measurable
  have hh := effort_bound H ht (testRate_meas hq hf.measurable)
    (testRate_expected hf hi) (testRate_nn _ _)
  have hp : 0 ≤ 4 * √(1+rowEnergy b γ (u t)) := by positivity
  have he (n) : Expected (full b γ).law (fun x => |clipped b γ (u t) n x|)
      (projectionCost (budget b γ f) (rowEnergy b γ (u t))) := by
    refine ((clipped_expected H ht hi n).add (hh.scale hp)).mono
      (((clip_meas _ _ hf.measurable _).comp measurable_fst.fst).mul
        (difference_meas hf.measurable)).abs (fun _ => abs_nonneg _) ?_
    exact clipped_abs_bound hf b γ n
  refine expected_limit he (fun _ _ => abs_nonneg _) (ae_of_all _ fun x => ?_)
  simp only [clipped,productTerm,abs_mul,abs_of_nonneg (clip_le _ _ _ _ _).1]
  exact (clip_tendsto _ _ _ _).mul_const _

theorem product_integral (H : S.Limit φ u) (ht : 0 ≤ t)
    (hi : Integrable (rateChange (flux b γ (u t)) (u t))) :
    (∫ x, productTerm b γ (u t) x ∂(full b γ).law) = rowEnergy b γ (u t) := by
  have hm := product_meas b γ (H.density t ht).measurable
  have hj := (integrable_norm_iff hm.aestronglyMeasurable).mp
    (product_control H ht hi).integrable
  rw [← integral_nested hj]
  apply integral_congr_ae
  filter_upwards with v
  rw [productTermFun, nested_test,score,rateChange]
  unfold flux
  ring
where
  productTermFun : productTerm b γ (u t) =
      fun x => score b γ (u t) (before x).1 * difference (u t) x := rfl

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
