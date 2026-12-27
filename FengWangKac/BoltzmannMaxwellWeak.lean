import FengWangKac.BoltzmannSmearBounds
import FengWangKac.BoltzmannProfile
import FengWangKac.BoltzmannOperator
import FengWangKac.BoltzmannFrequency

/-! # Identification of the Maxwell collision operator by bounded measurable tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

theorem maxwell_generator (hb : b.Cutoff) (P : UnitTest) (p : Pair) :
    (full b 0).pair.generator (fun q => P.val q.1) p =
      b.mass * (gainTest b P.val p - P.val p.1) := by
  haveI := angleLaw_prob hb (incoming p)
  have hi : Integrable (fun σ => P.val (outgoing p σ).1) (angleLaw b (incoming p)) :=
    Integrable.of_bound (P.property.1.comp
      (continuous_outgoing_right p).fst.measurable).aestronglyMeasurable 1
        (ae_of_all _ fun _ => P.property.2 _)
  have he := scaled_angleLaw hb (incoming p) (fun σ => P.val (outgoing p σ).1 - P.val p.1)
  rw [integral_sub hi (integrable_const _),show (∫ _ : Direction, P.val p.1 ∂angleLaw b (incoming p)) = P.val p.1 by simp,
    smul_eq_mul] at he
  refine Eq.trans ?_ he.symm
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Jump.move,Rate.pair_target,after]
  change full b 0 (p,σ) * (P.val (outgoing p σ).1 - P.val p.1) = _
  by_cases hp : speed p = 0
  · rw [unchanged (sub_eq_zero.mp (norm_eq_zero.mp hp)) σ,sub_self,mul_zero,smul_zero]
  rw [full_maxwell b p hp]
  rfl

theorem maxwell_weak (hb : b.Cutoff) (hf : PositiveDensity f) (P : UnitTest) :
    (∫ v, P.val v * Q (full b 0) f f v) =
      b.mass*(meanTest (gainLaw b (reference hf) (reference hf)) P.val -
        meanTest (reference hf) P.val) := by
  let g := fun p : Pair => P.val p.1
  have hg : Measurable g := P.property.1.comp measurable_fst
  have hG (p : Pair) : ‖g p‖ ≤ 1 := P.property.2 _
  have hw := maxwell_frequency hb
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hI := (hw.generator hi).bdd_mul hg.aestronglyMeasurable ⟨1,hG⟩
  have hj : Integrable (gainTest b P.val) (pairReference hf) :=
    Integrable.of_bound (measurable_gainTest hb P.property.1).aestronglyMeasurable _
      (ae_of_all _ (gainTest_bound hb P.property.2))
  have hk : Integrable g (pairReference hf) :=
    Integrable.of_bound hg.aestronglyMeasurable _ (ae_of_all _ hG)
  haveI := gainLaw_prob (μ := reference hf) (ν := reference hf) hb
  have he : meanTest (reference hf) P.val = ∫ p, g p ∂pairReference hf := by
    rw [pairReference,integral_prod _ hk]
    simp [g,meanTest]
  rw [he,meanTest,integral_gainLaw hb
    (Integrable.of_bound P.property.1.aestronglyMeasurable _ (ae_of_all _ P.property.2)),
    ← integral_sub hj hk,← integral_const_mul,pairReference_integral]
  refine Eq.trans ?_ ((hw.symmetric hi hg.aestronglyMeasurable hG).trans ?_)
  · refine Eq.trans ?_ (integral_prod _ hI).symm
    simp only [Q,g,integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  exact congrArg (product f f p * ·) (maxwell_generator hb P p)

end FengWangKac.Boltzmann
