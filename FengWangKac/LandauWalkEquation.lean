import FengWangKac.LandauWalkConsistencyLimit

/-! # The exact integral equation through the stopping time -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

namespace Limit

variable (Z : Limit 𝓜 B T f)

theorem generator_continuous (x : Velocity) :
    ContinuousOn (fun t => generator 𝓜 (Z.u t) x) (Icc 0 T) := by
  obtain ⟨K,_,hk⟩ := Z.bounds 2
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_continuousAt.mpr fun z => tendsto_iff_seq_tendsto.mpr ?_
  intro y hy
  refine generator_limit 𝓜 (seq := fun n => Z.u (y n).val) (fun n => Z.data (y n).property)
    (fun n => hk _ (y n).property) (Z.regular z.property) ?_ x
  intro I v
  have he : Tendsto (fun n => ((y n).val,v)) atTop (𝓝[Icc 0 T ×ˢ univ] (z.val,v)) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_subtype_val.tendsto z).comp hy).prodMk_nhds
      tendsto_const_nhds,Eventually.of_forall fun n => ⟨(y n).property,mem_univ _⟩⟩
  exact (Z.joint I (z.val,v) ⟨z.property,mem_univ _⟩).tendsto.comp he

theorem integral_interior (ht : t ∈ Ioo 0 Z.τ) (x : Velocity) :
    Z.u t x = f x + ∫ r in (0:ℝ)..t, generator 𝓜 (Z.u r) x := by
  have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2.le.trans Z.time.2⟩
  obtain ⟨C,hC,hc⟩ := rate_bound 𝓜 Z.start
  have hb (n r) : |(Z.p n).speed x r| ≤ C := hc _ _ ((Z.p n).index_le r) x
  have hi : Tendsto (fun n => ∫ r in (0:ℝ)..t, (Z.p n).speed x r)
      atTop (𝓝 (∫ r in (0:ℝ)..t, generator 𝓜 (Z.u r) x)) := by
    simp_rw [intervalIntegral.integral_of_le ht.1.le]
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => ((Z.p n).speed_measurable x).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun r => (Real.norm_eq_abs _).trans_le (hb n r)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Z.speed_limit ⟨hr.1.le,hr.2.trans ht'.2⟩ x
  have ha := ((Z.value t ht' x).sub (hi.const_add (f x))).abs
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  have hd := Z.fine.const_mul C
  rw [mul_zero] at hd
  apply le_of_tendsto_of_tendsto ha hd
  filter_upwards [Z.stopping.eventually (lt_mem_nhds ht.2)] with n hn
  exact (Z.p n).integral_error ht.1.le (le_of_lt hn) x hC.le (hb n)

theorem integral (ht : t ∈ Icc 0 Z.τ) (x : Velocity) :
    Z.u t x = f x + ∫ r in (0:ℝ)..t, generator 𝓜 (Z.u r) x := by
  have he : EqOn (fun t => Z.u t x)
      (fun t => f x + ∫ r in (0:ℝ)..t, generator 𝓜 (Z.u r) x) (Ioo 0 Z.τ) :=
    fun _ hs => Z.integral_interior hs x
  have h := Z.time.2
  have hi : IntervalIntegrable (fun r => generator 𝓜 (Z.u r) x) volume 0 Z.τ :=
    ((Z.generator_continuous x).mono
    (Icc_subset_Icc_right h)).intervalIntegrable_of_Icc Z.positive.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le Z.positive.le] at hc
  have hu : ContinuousOn (fun t => Z.u t x) (Icc 0 Z.τ) :=
    Z.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => ⟨⟨hs.1,hs.2.trans h⟩,mem_univ _⟩)
  exact he.of_subset_closure hu (continuousOn_const.add hc) Ioo_subset_Icc_self
    (by rw [closure_Ioo Z.positive.ne]) ht

end Limit

end Walk

end Landau

end FengWangKac
