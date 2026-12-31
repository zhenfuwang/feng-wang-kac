import FengWangKac.BoltzmannHSLzBump
import FengWangKac.BoltzmannHSLzDefs

/-! # Differentiating the shell likelihood with only one logarithmic derivative -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


def likelihood (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  product f f (atDirection S e)

def curl (f : Velocity → ℝ) (S : Shell) (e : Direction) :=
  cross (e : Velocity) (difference f (atDirection S e))

theorem at_cont (S : Shell) : Continuous (atDirection S) := by
  simp_rw [funext (at_pair S)]
  fun_prop

theorem likelihood_cont (hf : LogSlice f c C a A L) (S : Shell) : Continuous (likelihood f S) :=
  (hf.continuous.comp (at_cont S).fst).mul (hf.continuous.comp (at_cont S).snd)

theorem logGradient_cont (hf : LogSlice f c C a A L) : Continuous (logGradient f) :=
  (InnerProductSpace.toDual ℝ Velocity).symm.continuous.comp
    ((log_c1 hf.logControl).continuous_fderiv le_rfl)

theorem curl_cont (hf : LogSlice f c C a A L) (S : Shell) : Continuous (curl f S) := by
  have h := logGradient_cont hf
  exact Continuum.continuous_cross continuous_subtype_val
    ((h.comp (at_cont S).fst).sub (h.comp (at_cont S).snd))

theorem log_deriv {l : ℝ → Velocity} (hf : LogSlice f c C a A L)
    (hl : HasDerivAt l v t) :
    HasDerivAt (fun s => logDensity f (l s)) ⟪logGradient f (l t),v⟫_ℝ t := by
  rw [show ⟪logGradient f (l t),v⟫_ℝ = fderiv ℝ (logDensity f) (l t) v from
    representative_eval _ _]
  exact (hf.logControl.diff _).hasFDerivAt.comp_hasDerivAt _ hl

theorem likelihood_deriv (hf : LogSlice f c C a A L) (S : Shell)
    (X : Velocity) (e : Direction) (t : ℝ) :
    HasDerivAt (fun s => likelihood f S (rotate (flow X s) e))
      (likelihood f S (rotate (flow X t) e) * ((S.2:ℝ)/2) *
        ⟪curl f S (rotate (flow X t) e),X⟫_ℝ) t := by
  let r := (S.2:ℝ)/2
  let p := fun s => S.1 + r • frameMap (flow X s) e
  let q := fun s => S.1 - r • frameMap (flow X s) e
  let d := rotate (flow X t) e
  have hd := (flow_deriv X e t).const_smul r
  have h₁ : HasDerivAt p (r • cross X d) t := hd.const_add S.1
  have h₂ : HasDerivAt q (-(r • cross X d)) t := hd.const_sub S.1
  have he : (fun s => likelihood f S (rotate (flow X s) e)) =
      fun s => exp (logDensity f (p s) + logDensity f (q s)) := by
    funext s
    exact (shell_exp hf.density S _).symm
  rw [he]
  refine ((log_deriv hf h₁).add (log_deriv hf h₂)).exp |>.congr_deriv ?_
  have hz : atDirection S d = (p t,q t) := at_pair S d
  change exp (shellLog f S d) * _ = likelihood f S d * r * ⟪curl f S d,X⟫_ℝ
  rw [shell_exp hf.density,curl,difference,likelihood,hz,← Curvature.triple X (d:Velocity),
    inner_neg_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right]
  rw [real_inner_comm (cross X d) (logGradient f (p t)),
    real_inner_comm (cross X d) (logGradient f (q t))]
  dsimp only
  ring

end Fisher.LocalCap
end FengWangKac.Boltzmann
