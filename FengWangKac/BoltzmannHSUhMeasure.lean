import FengWangKac.BoltzmannHSUhSquare
import FengWangKac.BoltzmannHSEhSelection

/-! # Measurability and absolute integrability of the simultaneous-translation test -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

theorem center_slope_cont (hf : Datum f C a L) :
    Continuous (fun z : Velocity × Velocity => Appendix.Regularized.slope f z.1 z.2) := by
  have h : Weight f _ C a _ := ⟨hf.slice.bounds,hf.smooth⟩
  rw [h.score]
  exact ((hf.logarithm.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply continuous_snd

theorem center_curvature_cont (hf : Datum f C a L) : Continuous (curvature f) :=
  ((hf.logarithm.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).neg

theorem center_bend_cont (hf : Datum f C a L) :
    Continuous (fun z : Velocity × Velocity => bend f z.1 z.2 z.2) := by
  have h : Weight f _ C a _ := ⟨hf.slice.bounds,hf.smooth⟩
  have hs := center_slope_cont hf
  have hc : Continuous (fun z : Velocity × Velocity => curvature f z.1 z.2 z.2) :=
    (((center_curvature_cont hf).comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  refine ((hs.mul hs).sub hc).congr fun z => ?_
  simp only [h.bend_eq,curvature,← h.score,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem centerEval_measurable {α : Type*} [MeasurableSpace α] (hf : Datum f C a L)
    (p : ℝ) (he : Measurable e) (hk : Measurable k)
    {V : α → Velocity} {P : α → Pair} (hv : Measurable V) (hP : Measurable P) :
    Measurable (fun x => centerEval p (e (V x)) (k (V x))
      (Appendix.Regularized.slope f (V x)) f (P x)) := by
  have hs := (center_slope_cont hf).measurable
  have hb := (center_bend_cont hf).measurable
  unfold centerEval
  apply Finset.measurable_sum
  intro i _
  have hξ := (measurable_pi_apply i).comp (he.comp hv)
  have hi := (measurable_pi_apply i).comp (hk.comp hv)
  have h₀ := hs.comp (hv.prodMk hξ)
  have h₁ := hs.comp (hP.fst.prodMk hξ)
  have h₂ := hs.comp (hP.snd.prodMk hξ)
  have h₃ := hb.comp (hP.fst.prodMk hξ)
  have h₄ := hb.comp (hP.snd.prodMk hξ)
  have hh := ((h₃.add (h₁.mul h₂)).add (h₂.mul h₁)).add h₄
  exact ((measurable_const.mul (hi.pow_const (p-1))).mul
    ((((measurable_const.mul h₀).mul (h₁.add h₂)).sub (h₀.pow_const (2:ℕ))).sub hh)).sub
      (measurable_const.mul (hi.pow_const p))

theorem centerEvent_measurable (hf : Datum f C a L) (p : ℝ) (he : Measurable e)
    (hk : Measurable k) : Measurable (centerEvent p e k f) := by
  have ha : Measurable after := continuous_outgoing.measurable
  have hb : Measurable before := measurable_fst
  have hh := mass_measurable hf.smooth.continuous
  exact ((hh.comp ha).mul (centerEval_measurable hf p he hk hb.fst ha)).sub
    ((hh.comp hb).mul (centerEval_measurable hf p he hk hb.fst hb))

theorem centerEvent_integrable (hp : 1 < p) (hp' : p ≤ 2) (hf : Datum f C a L)
    (hc : b.Cutoff) (hγ : VerySoft γ) (he : Measurable e) (hk : Measurable k)
    (hm : ∀ v, Maximizer p (curvature f v) (e v) (k v)) :
    Integrable (centerEvent p e k f) (full b γ).law := by
  have hL := hf.nonneg
  exact cutoff_integrable hc hf.decay hγ (centerEvent_measurable hf p he hk)
    (by positivity : 0 ≤ 324*C^2*(L+1)^5) (centerEvent_bound hp hp' hf hm)

end Fisher.Hessian
end FengWangKac.Boltzmann
