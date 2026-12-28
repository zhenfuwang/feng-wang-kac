import FengWangKac.LandauCutLimitTime

/-! # The classical Coulomb equation before the limiting stopping time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem equation (ht : t ∈ Ioo 0 Z.τ) (x : Velocity) :
    HasDerivAt (fun r => Z.u r x) (operator (Z.u t) x) t := by
  have hc := (Z.operator_time x).mono Ioo_subset_Ioc_self
  have hd := intervalIntegral.integral_hasDerivAt_right
    (Z.operator_integrable (Ioo_subset_Icc_self ht) x)
    (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (hd.const_add (f x)).congr_of_eventuallyEq
  exact (isOpen_Ioo.eventually_mem ht).mono fun r hr => Z.integral hr x

theorem integral_closed (ht : t ∈ Icc 0 Z.τ) (x : Velocity) :
    Z.u t x = f x + ∫ r in (0:ℝ)..t, operator (Z.u r) x := by
  have hi := Z.operator_integrable (right_mem_Icc.mpr Z.positive.le) x
  have hc : Continuous (fun r => Z.u r x) :=
    Z.continuous.comp (continuous_id.prodMk continuous_const)
  have he : EqOn (fun r => Z.u r x)
      (fun r => f x + ∫ s in (0:ℝ)..r, operator (Z.u s) x) (Ioo 0 Z.τ) :=
    fun _ hr => Z.integral hr x
  have hj := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le Z.positive.le] at hj
  exact he.of_subset_closure hc.continuousOn (continuousOn_const.add hj) Ioo_subset_Icc_self
    (by rw [closure_Ioo Z.positive.ne]) ht

end Extraction

end Cut

end Landau

end FengWangKac
