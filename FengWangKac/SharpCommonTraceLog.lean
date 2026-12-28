import FengWangKac.SharpCommonTrace

/-! # Passing the ordered logarithmic bounds to the time trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

def AtTrace (_ : ℕ) (F : ℝ → ℝ) := Tendsto F (𝓝[>] 0) (𝓝 (F 0))

theorem trace_calculus : Calculus AtTrace :=
  ⟨fun _ => tendsto_const_nhds,fun a b => Tendsto.add a b,
    fun a b => Tendsto.sub a b,fun a b => Tendsto.mul a b,fun _ a => a⟩

namespace JetTrace

variable (x : JetTrace l L G H)

theorem pos (s : ℝ) (v : Velocity) : 0 < x.f s v := (x.profile s).pos v

theorem value (v : Velocity) : Tendsto (fun t => x.f t v) (𝓝[>] 0) (𝓝 (x.f 0 v)) :=
  x.jet [] v

theorem log_limit (I : Word) (hi : 0 < I.length) (v : Velocity) :
    Tendsto (fun t => partialD I (logDensity (x.f t)) v) (𝓝[>] 0)
      (𝓝 (partialD I (logDensity (x.f 0)) v)) := by
  exact trace_calculus.to_log 0 (f := x.f) (z := fun _ => v) x.pos x.smooth
    (fun J _ => (x.jet J v).div (x.value v) (x.pos 0 v).ne') I hi

theorem log_growth (G H : ℝ) (I : Word) (hi : 0 < I.length) :
    ∃ A > (0:ℝ), ∀ {l L : ℝ} (x : JetTrace l L G H) (v : Velocity),
      x.h ^ (I.length-2) * |partialD I (logDensity (x.f 0)) v| ≤ exp (A * bracket v) := by
  obtain ⟨A,hA,ha⟩ := Datum.log_growth G H I hi
  refine ⟨A,hA,fun x v =>
    le_of_tendsto ((x.log_limit I hi v).abs.const_mul (x.h ^ (I.length-2))) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  obtain ⟨d,hh,he⟩ := x.approx t ht
  simpa only [hh,he] using ha d v

end JetTrace

end Common

end FengWangKac.Sharp
