import FengWangKac.KacProcessPairGenerator

/-! # A quantitative integrable envelope for compact generator tests -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

theorem contributions (φ : Configuration N → ℝ) :
    generator φ = fun V => ∑ i, ∑ j ∈ Finset.Ioi i, contribution φ i j V := by
  funext V
  simp only [generator,systemDrift_eq,map_sum,contribution,Finset.mul_sum,Finset.sum_add_distrib]

theorem generator_split (W : RadialWeight N) (hn : 0 < N)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) : Split W (generator φ) := by
  have hc₁ := hc.fderiv_right (m := ∞) (by simp)
  have hc₂ := hc₁.fderiv_right (m := ∞) (by simp)
  obtain ⟨K,hK⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hc₁.continuous
  obtain ⟨B,hB⟩ := ((hk.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous hc₂.continuous
  have ha := (norm_nonneg (fderiv ℝ φ 0)).trans (hK 0)
  have hb := (norm_nonneg (fderiv ℝ (fderiv ℝ φ) 0)).trans (hB 0)
  rw [contributions]
  refine Split.sum _ (fun i V => ∑ j ∈ Finset.Ioi i, contribution φ i j V) (fun i _ => ?_)
  refine Split.sum _ (contribution φ i) (fun j hj => ?_)
  exact Split.of_pair W (Finset.mem_Ioi.mp hj).ne hk.isCompact
    (by positivity : 0 ≤ 8*K + 8*B) (fun V => contribution_bound hn i j (hK V) (hB V))
    (fun _ hv => contribution_zero i j hv)

end FengWangKac.KacProcess
