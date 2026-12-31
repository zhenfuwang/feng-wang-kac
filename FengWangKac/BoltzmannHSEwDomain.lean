import FengWangKac.BoltzmannHSEwWeight

/-! # Domain for integration by parts with weighted first variations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Fisher.Weighted
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {c C a A L B K M R T r s t d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {c' C' a' A' L' : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n k j : ℕ} {p : Pair} {σ : Direction}

variable {φ : Velocity → Velocity} {ψ : Velocity → ℝ}

/-- Weighted integrability for the usual first-order Fisher tests. -/
structure Strong (g : Velocity → ℝ) : Prop where
  diff : Differentiable ℝ g
  tested : ∀ {φ ψ K}, Test φ ψ K →
    Integrable (fun v => weight v * action φ ψ g v)

theorem operator_strong (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) : Strong (Q (full b γ) f f) :=
  ⟨operator_diff hf hb hc hγ,fun h => (weighted_action h hf hb hc hγ).1⟩

theorem density_strong (hf : Datum f C a L) : Strong f := by
  have h := hf.relative
  refine ⟨h.diff,?_⟩
  intro φ ψ K ht
  have hk := ht.nonneg
  have hl := hf.nonneg
  have hs : Integrable (fun v => weight v * (ψ v * f v)) := by
    refine ((moment_int hf.density hf.slice.bounds (show 0 < 6 by decide)).const_mul K).mono'
      (weight_continuous.measurable.mul (ht.scalar.mul hf.smooth.continuous.measurable)).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (weight_pos v).le,norm_mul,
      Real.norm_of_nonneg (hf.density.pos v).le,Real.norm_eq_abs,← sixth_eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ht.value v) (hf.density.pos v).le)
      (weight_pos v).le).trans_eq ?_
    unfold sixth
    ring
  have hm : Measurable (fun v => fderiv ℝ f v (φ v)) :=
    ((continuous_fst.clm_apply continuous_snd) :
      Continuous (fun z : (Velocity →L[ℝ] ℝ) × Velocity => z.1 z.2)).measurable.comp
        (h.diff'.continuous.measurable.prodMk ht.vector)
  simp only [action,mul_add]
  refine hs.add ?_
  refine ((moment_int hf.density hf.slice.bounds (show 0 < 7 by decide)).const_mul (L*K)).mono'
    (weight_continuous.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with v
  have hp := hf.density.pos v
  have hb := bracket_pos v
  rw [norm_mul,Real.norm_of_nonneg (weight_pos v).le]
  refine (mul_le_mul_of_nonneg_left (((fderiv ℝ f v).le_opNorm (φ v)).trans
    (mul_le_mul (h.first v) (ht.first v) (norm_nonneg _) (by positivity)))
      (weight_pos v).le).trans_eq ?_
  rw [weight_eq,linearEnergy,← bracket_sq]
  ring

theorem Strong.scalar (hg : Strong g) (h : SixthTest ψ K) :
    Integrable (fun v => ψ v * g v) := by
  have ht : Test (fun _ => 0) (fun v => ψ v / weight v) K := by
    refine ⟨h.nonneg,measurable_const,h.measurable.div weight_continuous.measurable,
      fun v => by rw [norm_zero]; exact mul_nonneg h.nonneg (linearEnergy_pos _).le,
      fun v => ?_⟩
    rw [abs_div,abs_of_pos (weight_pos v),div_le_iff₀ (weight_pos v),← Real.norm_eq_abs]
    exact (h.bound v).trans_eq (by unfold sixth; ring)
  refine (hg.tested ht).congr (ae_of_all _ fun v => ?_)
  dsimp only
  rw [action,map_zero,add_zero,← mul_assoc,mul_div_cancel₀ _ (weight_pos v).ne']

theorem multiplier (hg : Differentiable ℝ g) (v : Velocity) :
    action φ ψ (weight * g) v =
      weight v * action φ ψ g v + fderiv ℝ weight v (φ v) * g v := by
  rw [action,action,fderiv_mul (weight_diff v) (hg v)]
  simp only [Pi.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem Strong.domain (hg : Strong g) : Domain (weight * g) := by
  refine ⟨weight_diff.mul hg.diff,?_⟩
  intro φ ψ K ht
  change Integrable (fun v => action φ ψ (weight * g) v)
  simp_rw [multiplier hg.diff]
  exact (hg.tested ht).add (hg.scalar (weight_eval_bound ht.vector ht.nonneg ht.first))

end FengWangKac.Boltzmann.Fisher.Weighted
