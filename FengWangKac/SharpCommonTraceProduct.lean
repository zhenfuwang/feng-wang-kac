import FengWangKac.SharpCommonTraceLog

/-! # Limits of normalized common derivatives of product densities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

namespace JetTrace

variable (x : JetTrace l L G H)

abbrev product (n : ℕ) (s : ℝ) := tensorDensity (N := n) (x.f s)

theorem product_limit (V : Configuration n) :
    Tendsto (fun s => x.product n s V) (𝓝[>] 0) (𝓝 (x.product n 0 V)) :=
  tendsto_finset_prod _ fun i _ => x.value (V i)

theorem normalized_limit (V : Configuration n) (I : Word) (hi : 0 < I.length) :
    Tendsto (fun s => joint I (x.product n s) V / x.product n s V) (𝓝[>] 0)
      (𝓝 (joint I (x.product n 0) V / x.product n 0 V)) := by
  let F := fun s => vary (x.product n s) V
  have hlog (J : Word) (hj : 0 < J.length) :
      AtTrace (J.length-0) (logarithmic F (fun _ => 0) J) := by
    have he (s : ℝ) : logarithmic F (fun _ => 0) J s =
        ∑ i, partialD J (logDensity (x.f s)) (V i) :=
      logarithmic_product (x.smooth s) (x.pos s) J V
    unfold AtTrace
    rw [funext he]
    exact tendsto_finset_sum _ fun i _ => x.log_limit J hj (V i)
  have ha : ∀ s v, 0 < F s v := fun s _ => tensorDensity_pos (x.pos s) _
  have hz := trace_calculus.to_density 0 (f := F) (z := fun _ => 0) ha
    (fun s => vary_smooth (product_smooth (x.smooth s)) V) hlog I hi
  have he (s : ℝ) : normalized F (fun _ => 0) I s =
      joint I (x.product n s) V / x.product n s V := normalized_product _ _ _
  unfold AtTrace at hz
  rwa [funext he] at hz

end JetTrace

end Common

end FengWangKac.Sharp
