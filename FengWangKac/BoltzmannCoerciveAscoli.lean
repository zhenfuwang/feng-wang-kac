import FengWangKac.BoltzmannCoerciveCompact

/-! # Continuity of the limit of the reconstructed logarithms -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

open TopologicalSpace

theorem limit_ball (hs : ∀ n, OnBall R K (seq n))
    (hh : ∀ v, Tendsto (fun n => seq (φ n) v) atTop (𝓝 (h v))) : OnBall R K h := by
  refine ⟨fun v hv => le_of_tendsto (hh v).abs
    (Eventually.of_forall fun n => (hs (φ n)).bound v hv),fun v w hv hw => ?_⟩
  exact le_of_tendsto ((hh v).sub (hh w)).abs
    (Eventually.of_forall fun n => (hs (φ n)).lip v w hv hw)

theorem OnBalls.subsequence (hs : OnBalls seq) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : Velocity → ℝ, Continuous h ∧
      ∀ v, Tendsto (fun n => seq (φ n) v) atTop (𝓝 (h v)) := by
  choose M hM using fun i => hs.pointwise (denseSeq Velocity i)
  let u := fun n i => seq n (denseSeq Velocity i)
  have hc : IsCompact {w : ℕ → ℝ | ∀ i, w i ∈ Icc (-M i) (M i)} :=
    isCompact_pi_infinite (s := fun i => Icc (-M i) (M i)) (fun _ => isCompact_Icc)
  have hu (n) : u n ∈ {w : ℕ → ℝ | ∀ i, w i ∈ Icc (-M i) (M i)} := fun i => hM i n
  obtain ⟨w,_,φ,hφ,hw⟩ := hc.tendsto_subseq hu
  have hh (i) : CauchySeq (fun n => seq (φ n) (denseSeq Velocity i)) :=
    (tendsto_pi_nhds.mp hw i).cauchySeq
  choose h he using fun v => cauchySeq_tendsto_of_complete (hs.cauchy hh v)
  refine ⟨φ,hφ,h,continuous_iff_continuousAt.mpr fun v => ?_,he⟩
  obtain ⟨K,_,hk⟩ := hs (1+‖v‖) (le_add_of_nonneg_right (norm_nonneg _))
  exact (limit_ball hk he).continuousAt (lt_add_of_pos_left _ zero_lt_one)

end HardRelaxation

end FengWangKac.Boltzmann
