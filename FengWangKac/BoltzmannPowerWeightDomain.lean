import FengWangKac.BoltzmannPowerWeightAction
import FengWangKac.BoltzmannPowerWeightTests

/-! # Validity of the weighted integration by parts formula -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable (j₀ : ℕ)

structure Strong (g : Velocity → ℝ) : Prop where
  diff : Differentiable ℝ g
  tested : ∀ {φ ψ K}, Test φ ψ K →
    Integrable (fun v => (weight j₀) v * action φ ψ g v)

theorem operator_strong (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) : (Strong j₀) (Q (full b γ) f f) :=
  ⟨operator_diff hf hb hc hγ,fun h => ((weighted_action j₀) h hf hb hc hγ).1⟩

theorem density_strong (hf : Datum f C a L) : (Strong j₀) f := by
  have h := hf.relative
  refine ⟨h.diff,?_⟩
  intro φ ψ K ht
  have hk := ht.nonneg
  have hl := hf.nonneg
  have hs : Integrable (fun v => (weight j₀) v * (ψ v * f v)) := by
    refine ((moment_int hf.density hf.slice.bounds (show 0 < 2*(j₀+2) by omega)).const_mul K).mono'
      ((weight_continuous j₀).measurable.mul (ht.scalar.mul hf.smooth.continuous.measurable)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg ((weight_pos j₀) v).le,norm_mul,
      Real.norm_of_nonneg (hf.density.pos v).le,Real.norm_eq_abs,← (envelope_eq j₀)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht.value v) (hf.density.pos v).le)
      ((weight_pos j₀) v).le).trans_eq ?_
    unfold envelope
    ring
  have hm : Measurable (fun v => fderiv ℝ f v (φ v)) :=
    ((continuous_fst.clm_apply continuous_snd) :
      Continuous (fun z : (Velocity →L[ℝ] ℝ) × Velocity => z.1 z.2)).measurable.comp
        (h.diff'.continuous.measurable.prodMk ht.vector)
  simp only [action,mul_add]
  refine hs.add ?_
  refine ((moment_int hf.density hf.slice.bounds (show 0 < 2*(j₀+1)+3 by omega)).const_mul (L*K)).mono'
    ((weight_continuous j₀).measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hf.density.pos v
  have hb := bracket_pos v
  rw [norm_mul,Real.norm_of_nonneg ((weight_pos j₀) v).le]
  refine (mul_le_mul_of_nonneg_left (((fderiv ℝ f v).le_opNorm (φ v)).trans
    (mul_le_mul (h.first v) (ht.first v) (norm_nonneg _) (by positivity)))
      ((weight_pos j₀) v).le).trans_eq ?_
  rw [(weight_bracket j₀),pow_add (bracket v),linearEnergy,← bracket_sq]
  ring

variable {j₀} in
theorem Strong.scalar (hg : (Strong j₀) g) (h : (GrowthTest j₀) ψ K) :
    Integrable (fun v => ψ v * g v) := by
  have ht : Test (fun _ => 0) (fun v => ψ v / (weight j₀) v) K := by
    refine ⟨h.nonneg,measurable_const,h.measurable.div (weight_continuous j₀).measurable,
      fun v => by rw [norm_zero]; exact mul_nonneg h.nonneg (linearEnergy_pos _).le,
      fun v => ?_⟩
    rw [abs_div,abs_of_pos ((weight_pos j₀) v),div_le_iff₀ ((weight_pos j₀) v),← Real.norm_eq_abs]
    exact (h.bound v).trans_eq (by unfold envelope; ring)
  refine (hg.tested ht).congr (ae_of_all _ fun v => ?_)
  dsimp only
  rw [action,map_zero,add_zero,← mul_assoc,mul_div_cancel₀ _ ((weight_pos j₀) v).ne']

theorem multiplier (hg : Differentiable ℝ g) (v : Velocity) :
    action φ ψ ((weight j₀) * g) v =
      (weight j₀) v * action φ ψ g v + fderiv ℝ (weight j₀) v (φ v) * g v := by
  rw [action,action,fderiv_mul ((weight_diff j₀) v) (hg v)]
  simp only [Pi.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

variable {j₀} in
theorem Strong.domain (hg : (Strong j₀) g) : Domain ((weight j₀) * g) := by
  refine ⟨(weight_diff j₀).mul hg.diff,?_⟩
  intro φ ψ K ht
  change Integrable (fun v => action φ ψ ((weight j₀) * g) v)
  simp_rw [(multiplier j₀) hg.diff]
  exact (hg.tested ht).add (hg.scalar ((weight_eval_bound j₀) ht.vector ht.nonneg ht.first))

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
