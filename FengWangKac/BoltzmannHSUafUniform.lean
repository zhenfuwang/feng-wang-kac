import FengWangKac.BoltzmannHSUafVelocity

/-! # Uniform total variation bounds for the signed collision measures -/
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



open StrongLimit
variable {b' : Angular} {se : ℕ → Velocity → ℝ} {W₁ W₂ : Rate}

def variationPrice (b : Angular) (γ B I : ℝ) :=
  2*Temporal.cost γ B I*ClassicalUpgrade.moment b

theorem VariationControl.expected (hf : VariationControl f γ B I) (hb : FirstMoment b) :
    Expected events (fun x => |signed (full b γ) f x|) (variationPrice b γ B I) := by
  have hh := orbit_expected hb γ hf.density.measurable
    (measurable_const (a := (1:ℝ))) (fun _ => zero_le_one)
    (K := 2*Temporal.cost γ B I) (fun s _ => by simpa only [mul_one] using hf.orbit s)
  simp only [mul_one] at hh
  refine ⟨(signed_integrable (hf.integrable hb)).abs,le_trans ?_ hh.le⟩
  have he : (∫ x, |difference f x| ∂(full b γ).law) =
      ∫ x, full b γ x * |difference f x| ∂events := (full b γ).pair.law_integral _
  simp only [he,signed,abs_mul,abs_of_nonneg ((full b γ).nonneg _),le_refl]

def schemePrice (S : Scheme b γ f) :=
  variationPrice (comparison S) γ (cubicCap f) (information f) +
    variationPrice (comparison S) (-2) (cubicCap f) (information f)

theorem scheme_variation (S : Scheme b γ f) (ht : 0 ≤ t) (n : ℕ) :
    Expected events (fun x => |signed (rate S n) (S.path n t) x|) (schemePrice S) := by
  have h₁ := (path_control S ht S.soft n).expected (comparison_first S)
  have h₂ : VerySoft (-2) := ⟨by norm_num,le_rfl⟩
  have h₃ := (path_control S ht h₂ n).expected (comparison_first S)
  refine (h₁.add h₃).mono (signed_meas _ (path_control S ht S.soft n).density.measurable).abs
    (fun _ => abs_nonneg _) ?_
  intro x
  simp only [signed,abs_mul,abs_of_nonneg ((rate S _).nonneg _),
    abs_of_nonneg ((full _ _).nonneg _)]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (comparison_le S _ _) (abs_nonneg _)

def errorPrice (S : Scheme b γ f) :=
  schemePrice S + variationPrice b γ (cubicCap f) (information f)

theorem velocity_bound (H : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    ‖velocityL1 (softQ (S.law n) (exponent γ n) (S.path n t))
      (flux b γ (u t))‖ ≤ errorPrice S := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  have hκ := S.kinetic n
  have hb := S.first_law n
  have hi := (path_control S ht hκ n).integrable hb
  have hj := H.difference_integrable ht
  have hh := (scheme_variation S ht n).add ((limit_control H ht S.soft).expected S.base)
  have hz := soft_distance hf (H.density t ht).measurable hb.folded hκ hi hj
  rw [Real.norm_of_nonneg (show 0 ≤ velocityL1 _ _ from
    integral_nonneg fun _ => abs_nonneg _)]
  exact hz.trans ((integral_mono (gap_integrable hi hj) hh.integrable
    (fun _ => abs_sub _ _)).trans hh.le)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
