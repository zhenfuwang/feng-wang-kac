import FengWangKac.BoltzmannAppendixCollisionLimit

/-! # Passing through a variable stopping time in the integrated equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ} {P : Velocity →L[ℝ] ℝ}

theorem moving_integral {F : ℕ → ℝ → ℝ}
    (hs : ∀ n, 0 ≤ stops n) (ht : 0 ≤ t) (hl : Tendsto stops atTop (𝓝 τ)) (he : t ≤ τ)
    (hi : ∀ n, IntervalIntegrable (F n) volume 0 (stops n))
    (hB : 0 ≤ B) (hb : ∀ n r, r ∈ Ioc 0 (stops n) → ‖F n r‖ ≤ B)
    (hh : ∀ r ∈ Ioo 0 t, Tendsto (fun n => F n r) atTop (𝓝 (H r))) :
    IntervalIntegrable H volume 0 t ∧
      Tendsto (fun n => ∫ r in (0:ℝ)..min t (stops n), F n r) atTop (𝓝 (∫ r in (0:ℝ)..t, H r)) := by
  let G := fun n => (Ioc 0 (min t (stops n))).indicator (F n)
  have hm (n) : AEStronglyMeasurable (G n) (volume.restrict (Ioc 0 t)) := by
    have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hs n)).mp (hi n)
    have hk := hj.mono_set (Ioc_subset_Ioc_right (min_le_right t (stops n)))
    exact (hk.integrable_indicator measurableSet_Ioc).aestronglyMeasurable.restrict
  have hu (n r) : ‖G n r‖ ≤ B := by
    by_cases h : r ∈ Ioc 0 (min t (stops n))
    · rw [show G n r = F n r from indicator_of_mem h _]
      exact hb n r ⟨h.1,h.2.trans (min_le_right _ _)⟩
    rw [show G n r = 0 from indicator_of_notMem h _,norm_zero]
    exact hB
  have hd : ∀ᵐ r ∂volume.restrict (Ioc 0 t), Tendsto (fun n => G n r) atTop (𝓝 (H r)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine (hh r hr).congr' ?_
    filter_upwards [hl.eventually (lt_mem_nhds (hr.2.trans_le he))] with n hn
    exact (indicator_of_mem (show r ∈ Ioc 0 (min t (stops n)) from
      ⟨hr.1,le_min hr.2.le (le_of_lt hn)⟩) (F n)).symm
  have hc : Integrable (fun _ => B) (volume.restrict (Ioc 0 t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    (hc.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hd) ?_),?_⟩
  · filter_upwards [hd] with r hr
    exact le_of_tendsto hr.norm (Eventually.of_forall fun n => hu n r)
  rw [intervalIntegral.integral_of_le ht]
  refine (tendsto_integral_of_dominated_convergence _ hm hc
    (fun n => ae_of_all _ (hu n)) hd).congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [intervalIntegral.integral_of_le (le_min ht (hs n))]
  unfold G
  rw [setIntegral_indicator measurableSet_Ioc,
    inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (min_le_left t (stops n)))]

end Appendix

end FengWangKac.Boltzmann
