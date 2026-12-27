import FengWangKac.BoltzmannHardFrequency
import FengWangKac.BoltzmannStrongEntropy

/-! # Particle evolution for rates bounded on every pair energy sublevel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal

def LocalFrequency (W : Rate) (B : ℝ → ℝ) : Prop :=
  ∀ K, (W.below K).pair.Bounded (B K)

theorem hard_local (hb : b.Cutoff) (hγ : 0 < γ) :
    LocalFrequency (full b γ) (hardBound b γ) := hard_bounded hb hγ

namespace LocalFrequency

def form (h : LocalFrequency W B) (hn : 2 ≤ n) (K : ℝ) := particleForm hn (h K)

theorem increasing (h : LocalFrequency W B) (hn : 2 ≤ n) : Form.Increasing (h.form hn) :=
  fun _ _ hle => particle_mono hn (h _) (h _) (W.below_mono hle)

def flow (h : LocalFrequency W B) (hn : 2 ≤ n) (t : ℝ) (x : State n) :=
  limUnder atTop (fun K => (h.form hn K).flow t x)

theorem limit (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (x : State n) :
    Tendsto (fun K => (h.form hn K).flow t x) atTop (𝓝 (h.flow hn t x)) :=
  tendsto_nhds_limUnder ((h.increasing hn).flow_limit ht x)

@[simp] theorem zero (h : LocalFrequency W B) (hn : 2 ≤ n) (x : State n) :
    h.flow hn 0 x = x := by
  have he := h.limit hn le_rfl x
  simp only [Form.flow_zero] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem envelope (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hy : Envelope y) (hx : x ∈ Icc 0 y) : h.flow hn t x ∈ Icc 0 y :=
  isClosed_Icc.mem_of_tendsto (h.limit hn ht x)
    (Eventually.of_forall fun K => hy.flow_mem hn (h K) ht hx)

theorem l1 (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (hy : Envelope y) (hx : x ∈ Icc 0 y) :
    Tendsto (fun K => ∫ V, |(h.form hn K).flow t x V - h.flow hn t x V|) atTop (𝓝 0) :=
  dominated_l1 (h.limit hn ht x) hy.integrable
    (Eventually.of_forall fun K => hy.flow_mem hn (h K) ht hx) (h.envelope hn ht hy hx)

theorem symmetric (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t)
    (he : ExchangeableDensity x) : ExchangeableDensity (h.flow hn t x) := by
  apply (exchangeable_iff _).mpr
  intro ρ
  have hl := h.limit hn ht x
  refine tendsto_nhds_unique_of_eventuallyEq (((perm ρ).continuous.tendsto _).comp hl) hl ?_
  exact Eventually.of_forall fun K =>
    (exchangeable_iff _).mp (flow_exchangeable hn (h K) ht he) ρ

theorem conserves (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (x : State n) :
    Conserves x (h.flow hn t x) := by
  intro g hg
  have hl := (h.limit hn ht x).inner (tendsto_const_nhds (x := hg.toLp _)) (𝕜 := ℝ)
  refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds ?_
  exact Eventually.of_forall fun K => flow_conserves hn (h K) ht x g hg

theorem law (h : LocalFrequency W B) (hn : 2 ≤ n) (ht : 0 ≤ t) (hf : GaussianDatum f C a) :
    ParticleLaw f C a (h.flow hn t (hf.initial n)) :=
  hf.particle_law (h.envelope hn ht (upper_envelope n C hf.decay) (hf.initial_mem n))
    (h.symmetric hn ht (hf.initial_exchangeable n)) (h.conserves hn ht _)

end LocalFrequency
end FengWangKac.Boltzmann
