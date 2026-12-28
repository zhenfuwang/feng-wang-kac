import FengWangKac.BoltzmannLongEquilibrium

/-! # Exhaustion of the full collision measure by bounded frequency laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

def portion (b : Angular) (γ ε : ℝ) : Set Event :=
  {x | GoodCut b ε ∧ cutoff b γ ε x = full b γ x}

theorem portion_cover (hb : b.Folded) (γ : ℝ) :
    AECover (full b γ).law (𝓝[>] (0:ℝ)) (portion b γ) := by
  refine ⟨ae_of_all _ fun x =>
    (eventually_good_cut hb).and (eventually_full hb γ x),fun ε => ?_⟩
  exact (MeasurableSet.const _).inter
    (measurableSet_eq_fun (cutoff b γ ε).measurable (full b γ).measurable)

theorem portion_rate (he : GoodCut b ε) (γ : ℝ) (F : Event → ℝ) (x : Event) :
    full b γ x * (portion b γ ε).indicator F x = cutoff b γ ε x * F x := by
  by_cases hx : cutoff b γ ε x = full b γ x
  · rw [indicator_of_mem (show x ∈ portion b γ ε from ⟨he,hx⟩),hx]
  rw [indicator_of_notMem (show x ∉ portion b γ ε from fun h => hx h.2),mul_zero]
  have hz : cutoff b γ ε x = 0 := by
    rw [cutoff_eq] at hx ⊢
    split_ifs at hx ⊢ <;> simp_all
  rw [hz,zero_mul]

theorem portion_integral (he : GoodCut b ε) (γ : ℝ) (F : Event → ℝ) :
    (∫ x in portion b γ ε, F x ∂(full b γ).law) = ∫ x, F x ∂(cutoff b γ ε).law := by
  rw [← integral_indicator ((portion_cover he.folded γ).measurableSet ε)]
  change (∫ x, (portion b γ ε).indicator F x ∂(full b γ).pair.law) =
    ∫ x, F x ∂(cutoff b γ ε).pair.law
  rw [(full b γ).pair.law_integral,(cutoff b γ ε).pair.law_integral]
  exact integral_congr_ae (ae_of_all _ (portion_rate he γ F))

theorem cut_exhaustion (hb : b.Folded) (γ : ℝ) {F : Event → ℝ}
    (hp : ∀ x, 0 ≤ F x) (hi : ∀ ε, GoodCut b ε → Integrable F (cutoff b γ ε).law)
    (ht : Tendsto (fun ε => ∫ x, F x ∂(cutoff b γ ε).law) (𝓝[>] (0:ℝ)) (𝓝 K)) :
    Integrable F (full b γ).law ∧ (∫ x, F x ∂(full b γ).law) = K := by
  have hc := portion_cover hb γ
  have hj (ε : ℝ) : IntegrableOn F (portion b γ ε) (full b γ).law := by
    by_cases he : GoodCut b ε
    · apply (integrable_indicator_iff (hc.measurableSet _)).mp
      apply ((full b γ).pair.law_integrable).mpr
      exact (((cutoff b γ ε).pair.law_integrable).mp (hi ε he)).congr
        (ae_of_all _ fun x => (portion_rate he γ F x).symm)
    simp [portion,he]
  have ht' : Tendsto (fun ε => ∫ x in portion b γ ε, F x ∂(full b γ).law)
      (𝓝[>] (0:ℝ)) (𝓝 K) :=
    ht.congr' ((eventually_good_cut hb).mono fun _ he => (portion_integral he γ F).symm)
  have h := hc.integrable_of_integral_tendsto_of_nonneg_ae K hj (ae_of_all _ hp) ht'
  exact ⟨h,tendsto_nhds_unique (hc.integral_tendsto_of_countably_generated h) ht'⟩

end LongTime

end FengWangKac.Boltzmann
