import FengWangKac.BoltzmannLongChanges

/-! # Cutoff weak identities for unbounded tests and the noncutoff collision invariants -/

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

theorem QuadraticTest.cut_weak (h : QuadraticTest ψ K) (hf : LogSlice f c C a A L)
    (he : GoodCut b ε) (hγ : VerySoft γ) :
    let W := cutoff b γ ε
    Integrable (fun x => product f f (before x) * collisionChange ψ x) W.law ∧
    (∫ v, ψ v * Q W f f v) =
      (1/2:ℝ) * ∫ x, product f f (before x) * collisionChange ψ x ∂W.law := by
  let W := cutoff b γ ε
  have hw := (he.part hγ).bounded
  have hc (j : ℕ) := Q_weak hw hf.density.integrable (h.cap j).measurable (capTest_bound ψ j)
  have hq := Q_integrable hw hf.density.integrable hf.density.integrable
  have hi := energy_bell (half_pos (half_pos hf.bounds.decay)) (fluxConstant L C a b)
  have hu : Tendsto (fun j => ∫ v, capTest ψ j v * Q W f f v) atTop
      (𝓝 (∫ v, ψ v * Q W f f v)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun j =>
      (h.cap j).measurable.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (hi.const_mul K) (fun j => ae_of_all _ fun v =>
        (h.cap j).majorant (cut_majorant hf he hγ v)) ?_
    filter_upwards with v
    exact tendsto_const_nhds.congr' ((capTest_eventually ψ v).mono fun _ hj =>
      congrArg (fun y => y * Q W f f v) hj.symm)
  have hd : Integrable (weightedDensity f) := energy_density hf
  have hb : Integrable (fun x => 4*K * product (weightedDensity f) (weightedDensity f)
      (before x)) W.law := (hw.source (hd.mul_prod hd)).const_mul _
  let F := fun j x => product f f (before x) * collisionChange (capTest ψ j) x
  let G := fun x => product f f (before x) * collisionChange ψ x
  have hm (j : ℕ) : AEStronglyMeasurable (F j) W.law := (hc j).1.aestronglyMeasurable
  have ht : ∀ᵐ x ∂W.law, Tendsto (fun j => F j x) atTop (𝓝 (G x)) := by
    filter_upwards with x
    exact tendsto_const_nhds.congr' ((capChange_eventually ψ x).mono fun _ hj =>
      congrArg (fun y => product f f (before x)*y) hj.symm)
  have hv := tendsto_integral_of_dominated_convergence _ hm hb
    (fun j => ae_of_all _ ((h.cap j).weighted hf.density)) ht
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
    (ae_of_all _ (h.weighted hf.density)),tendsto_nhds_unique hu ?_⟩
  exact (hv.const_mul (1/2:ℝ)).congr' (Eventually.of_forall fun j => (hc j).2.symm)

theorem QuadraticTest.invariant (h : QuadraticTest ψ K) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (hi : ∀ x, collisionChange ψ x = 0) :
    (∫ v, ψ v * softQ b γ f v) = 0 := by
  refine tendsto_nhds_unique (h.cut_limit hf hb hγ) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_good_cut hb] with ε he
  rw [(h.cut_weak hf he hγ).2]
  simp [hi]

end LongTime

end FengWangKac.Boltzmann
