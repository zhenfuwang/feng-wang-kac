import FengWangKac.BoltzmannWeightedDissGrazing
import FengWangKac.BoltzmannCenterLimit

/-! # Time continuity of the weighted dissipation on regular trajectories -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem cost_limit (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) (x : Event) :
    Tendsto (fun n => cost j₀ (seq n) x) atTop (𝓝 (cost j₀ f x)) := by
  have hd (v : Velocity) : Tendsto (fun n => logGradient (seq n) v) atTop
      (𝓝 (logGradient f v)) :=
    (InnerProductSpace.toDual ℝ Velocity).symm.continuous.continuousAt.tendsto.comp
      (score_limit (fun n => (hs n).logControl) (log_limit hs ht) v)
  have hp (p : Pair) := (ht p.1).mul (ht p.2)
  have hg (p : Pair) := (hd p.1).add (hd p.2)
  exact (hp (before x)).mul (((((hg (before x)).sub (hg (after x))).norm.pow 2).const_mul
    (floorWeight j₀ (after x)/2)).add
    ((((hd (before x).1).sub (hd (after x).1)).norm.pow 2).const_mul (surplus j₀ (after x)/4)))

def majorant (C a L : ℝ) (x : Event) :=
  3*C^2*L^2 * (pairBell a x.1 * pairSize x.1 ^ (j₀+1+3)) * (1 - cosine x.1 x.2)

theorem majorant_int (hb : b.Folded) (ha : 0 < a) (hγ : VerySoft γ) (C L : ℝ) :
    Integrable (majorant j₀ C a L) (full b γ).law := by
  have hm : Measurable (fun p => 3*C^2*L^2 * (pairBell a p * pairSize p ^ (j₀+1+3))) := by
    unfold pairBell pairSize energy
    fun_prop
  apply grazing_integrable (m₀ := j₀+1+3) hb ha hγ
    ((hm.comp measurable_fst).mul (measurable_const.sub measurable_cosine))
    (by positivity : 0 ≤ 3*C^2*L^2)
  intro x
  change |majorant j₀ C a L x| ≤ majorant j₀ C a L x
  have h₁ := pairSize_pos x.1
  have h₂ : 0 ≤ 1-cosine x.1 x.2 := sub_nonneg.mpr (dot_le _ _)
  unfold majorant pairBell
  exact (abs_of_nonneg (by positivity)).le

theorem diss_limit (hb : b.Folded) (hγ : VerySoft γ) (hs : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    Tendsto (fun n => diss j₀ b γ (seq n)) atTop (𝓝 (diss j₀ b γ f)) := by
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (measurable_cost j₀ (hs n)).aestronglyMeasurable)
    (majorant_int j₀ hb (hs 0).bounds.decay hγ C L)
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ (cost_limit j₀ hs ht))
  rw [Real.norm_of_nonneg (cost_nonneg j₀ (hs n).density x)]
  exact cost_bound j₀ (hs n) x.1 x.2

theorem diss_continuous (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) :
    ContinuousOn (fun t => diss j₀ b γ (u t)) (Icc 0 T) := by
  intro t ht
  apply tendsto_of_seq_tendsto
  intro ts hs
  have he : ∀ᶠ n in atTop, ts n ∈ Icc 0 T := hs.eventually self_mem_nhdsWithin
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  apply (tendsto_add_atTop_iff_nat N).mp
  apply diss_limit j₀ hb hγ (fun n => hu.slice _ (hN (n+N) (Nat.le_add_left _ _)))
  intro v
  exact ((hu.continuous_time v t ht).tendsto.comp hs).comp (tendsto_add_atTop_nat N)

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
