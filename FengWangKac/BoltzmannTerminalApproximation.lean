import FengWangKac.BoltzmannTerminalCharge
import FengWangKac.BoltzmannTerminalProfile

/-! # Entropy and reverse chi-squared approximation of an unbounded density -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}

theorem clip_meas (hf : AEStronglyMeasurable f volume) (a d : ℝ) (n : ℕ) :
    AEStronglyMeasurable (clipped a d n f) volume := by
  have ht := (continuous_thermal a 0).aemeasurable (μ := volume)
  have hw := (show ContDiff ℝ 2 (window n) from (window n).contDiff).continuous.aemeasurable (μ := volume)
  have he := (hf.aemeasurable.div ht).sub_const d
  exact (ht.mul (aemeasurable_const.add (hw.mul
    (he.div (aemeasurable_const.add (he.div_const _)))))).aestronglyMeasurable

theorem Base.self (hf : Base f a d) : Enclosed f f a d 1 :=
  ⟨hf.positive.integrable.1,hf.le,fun v => (one_mul (f v)).symm.le⟩

theorem Base.clipped (hf : Base f a d) (n : ℕ) :
    Enclosed f (clipped a d n f) a d 1 :=
  ⟨clip_meas hf.positive.integrable.1 a d n,fun v => (clipped_bounds hf.temp (hf.lower v) n).1,
    fun v => ((clipped_bounds hf.temp (hf.lower v) n).2.1).trans_eq (one_mul _).symm⟩

def clipCost (d : ℝ) (n : ℕ) := (d + ((n:ℝ)+1)) / d

theorem clip_control (hf : Base f a d) (hg : AEStronglyMeasurable g volume)
    (hl : ∀ v, d ≤ relativeProfile a g v) (n : ℕ) :
    Enclosed f (clipped a d n g) a d (clipCost d n) := by
  have hd := hf.floor
  refine ⟨clip_meas hg a d n,fun v => (clipped_bounds hf.temp (hl v) n).1,fun v => ?_⟩
  have h₀ : 0 ≤ clipCost d n := by unfold clipCost; positivity
  refine (clipped_bounds hf.temp (hl v) n).2.2.trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hf.le v) h₀))
  unfold clipCost
  field_simp

theorem clip_limit (hf : Base f a d)
    (ht : Tendsto (fun j => seq j v) atTop (𝓝 (f v))) (n : ℕ) :
    Tendsto (fun j => clipped a d n (seq j) v) atTop (𝓝 (clipped a d n f v)) := by
  have hu := (ht.div_const (thermal a 0 v)).sub_const d
  have h₀ : 0 < 1 + (f v / thermal a 0 v - d) / ((n:ℝ)+1) := by
    have he : 0 ≤ f v / thermal a 0 v - d := sub_nonneg.mpr (hf.lower v)
    positivity
  exact Tendsto.const_mul _ (Tendsto.const_add _ (Tendsto.const_mul _
    (hu.div ((hu.div_const ((n:ℝ)+1)).const_add 1) h₀.ne')))

/-- The input approximants need no common upper bound or derivative bound. -/
theorem approximation (hf : Base f a d) (hs : ∀ j, ContDiff ℝ 2 (seq j))
    (hl : ∀ j v, d ≤ relativeProfile a (seq j) v)
    (ht : ∀ᵐ v ∂volume, Tendsto (fun j => seq j v) atTop (𝓝 (f v))) (hε : 0 < ε) :
    ∃ g m L, RegularSlice g a m L ∧ charge f g < ε := by
  have he := charge_limit hf hf.self hf.clipped (ae_of_all _ (fun v => clipped_limit hf.temp f v d))
  rw [charge_self hf] at he
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  have hc := charge_limit hf (clip_control hf hf.positive.integrable.1 hf.lower n)
    (fun j => clip_control hf (hs j).continuous.aestronglyMeasurable (hl j) n)
    (ht.mono fun _ hv => clip_limit hf hv n)
  obtain ⟨j,hj⟩ := (hc.eventually (gt_mem_nhds hn)).exists
  obtain ⟨hp,L,hu⟩ := admissible hf.temp hf.floor (hs j) (hl j) n
  refine ⟨_,_,L,hu,?_⟩
  rw [charge_normalize hf (clip_control hf (hs j).continuous.aestronglyMeasurable (hl j) n) hp]
  exact hj

end Continuation.Terminal
end FengWangKac.Boltzmann
