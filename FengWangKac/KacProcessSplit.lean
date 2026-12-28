import FengWangKac.KacProcessNoise

/-! # An integrable small remainder and a bounded principal term -/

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

/-- A quantitative form of uniform integrability at scale δ. -/
def Split (W : RadialWeight N) (f : Configuration N → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ g : Configuration N → ℝ, Integrable g W.law ∧
    (∀ V, 0 ≤ g V) ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ V,
      |f V| ≤ C * (δ⁻¹)^3 + δ * g V

namespace Split

theorem sum {ι : Type*} (s : Finset ι) (u : ι → Configuration N → ℝ)
    (h : ∀ i ∈ s, Split W (u i)) : Split W (fun V => ∑ i ∈ s, u i V) := by
  classical
  unfold Split at *
  choose! c hc g hg hp hb using h
  refine ⟨∑ i ∈ s, c i,Finset.sum_nonneg hc,fun V => ∑ i ∈ s, g i V,
    integrable_finset_sum _ hg,fun V => Finset.sum_nonneg fun i hi => hp i hi V,?_⟩
  intro δ hd he V
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => hb i hi δ hd he V)

theorem of_pair (W : RadialWeight N) (h : i ≠ j) (hS : IsCompact S) (hK : 0 ≤ K)
    (hb : ∀ V, |f V| ≤ K * cost (V i - V j)) (hz : ∀ V ∉ S, f V = 0) : Split W f := by
  let g := S.indicator (fun V => radialCost (V i - V j))
  have hg : Integrable g W.law := radial_pair W h hS
  have hp (V) : 0 ≤ g V := Set.indicator_nonneg (fun _ _ => radial_nonneg _) _
  refine ⟨2*K,by positivity,fun V => K * g V,hg.const_mul _,
    fun V => mul_nonneg hK (hp V),?_⟩
  intro δ hd he V
  by_cases hv : V ∈ S
  · refine (hb V).trans ((mul_le_mul_of_nonneg_left (split_cost hd he _) hK).trans_eq ?_)
    dsimp only
    rw [show g V = radialCost (V i - V j) from Set.indicator_of_mem hv _]
    ring
  rw [hz V hv,abs_zero]
  have := hp V
  positivity

end Split

end FengWangKac.KacProcess
