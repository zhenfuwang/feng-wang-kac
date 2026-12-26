import FengWangKac.TensorWeak
import FengWangKac.EmpiricalChaos
import FengWangKac.MarginalSequence

/-!
# Weak marginal convergence and convergence in probability

For exchangeable densities the weak convergence of every fixed marginal
is equivalent to convergence in probability against every continuous
test bounded in absolute value by one. Neither direction uses entropy.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace FengWangKac

variable {F : ∀ n, Configuration n → ℝ} {f : Velocity → ℝ}

theorem weakChaos_iff_tensor (hF : ProbabilityFamily F) (hf : PositiveDensity f) :
    WeakChaos hF hf ↔ TensorChaos F f := by
  unfold WeakChaos TensorChaos
  refine forall_congr' fun k => forall_congr' fun hk => ?_
  rw [tendsto_probabilityMeasure_iff_tensorTest]
  refine forall_congr' fun φ => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [hf.integral_productLaw]
  exact tendsto_congr' (hF.observable hf hk (tensorTest φ))

theorem weakChaos_iff_empirical (hF : ProbabilityFamily F) (hf : PositiveDensity f)
    (hx : ∀ n, 0 < n → ExchangeableDensity (F n)) :
    WeakChaos hF hf ↔ EmpiricalConvergence F f :=
  (weakChaos_iff_tensor hF hf).trans (tensorChaos_iff_empirical hf
    (fun n hn => ⟨(hF n hn).1,(hF n hn).2,hx n hn⟩))

end FengWangKac
