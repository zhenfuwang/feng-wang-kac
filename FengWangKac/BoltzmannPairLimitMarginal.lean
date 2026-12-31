import FengWangKac.BoltzmannPairLimitSample

/-! # One-sided changes of reference for marginal tests with a lower bound -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem tested_entropy (hf : PositiveDensity f) (hg : PositiveDensity g)
    (hi : EntropyPair F (tensorDensity f)) (hj : EntropyPair F (tensorDensity g))
    (hψ : Test ψ M) (hl : ∀ v, ψ v ≤ log (f v/g v)) :
    normalizedEntropy F (tensorDensity f) ≤
      normalizedEntropy F (tensorDensity g) - expectation F (sampleMean ψ) := by
  have he : expectation F (sampleMean ψ) ≤ normalizedEntropy F (tensorDensity g) -
      normalizedEntropy F (tensorDensity f) := by
    have hu : Integrable (fun V => F V * sampleSum ψ V) :=
      right_int hi.integrable_left (measurable_sampleSum hψ.measurable)
        (fun V => label_bound V (fun i => hψ.bound (V i)))
    rw [sampleMean_eq,expectation,normalizedEntropy,normalizedEntropy,
      ← mul_sub,← integral_sub hj.integrable hi.integrable]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae hu (hj.integrable.sub' hi.integrable) ?_)
      (by positivity)
    filter_upwards [hi.nonneg] with V hv
    have hx : sampleSum ψ V ≤ log (tensorDensity f V) - log (tensorDensity g V) := by
      rw [log_tensor hf,log_tensor hg,← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ => (hl (V i)).trans_eq
        (log_div (hf.pos _).ne' (hg.pos _).ne')
    by_cases h : F V = 0
    · simp [entropyDensity,h]
    rw [entropyDensity,entropyDensity,log_div h (tensorDensity_pos hg.pos _).ne',
      log_div h (tensorDensity_pos hf.pos _).ne']
    linarith only [mul_le_mul_of_nonneg_left hx hv]
  exact le_sub_comm.mp he

theorem approximate_log (hf : PositiveDensity f) (hm : Measurable f)
    (hg : Measurable g) (hb : ∀ v, c ≤ log (f v/g v))
    (hi : Integrable (fun v => f v * log (f v/g v))) (hε : 0 < ε) :
    ∃ ψ M, Test ψ M ∧ (∀ v, ψ v ≤ log (f v/g v)) ∧
      velocityEntropy f g - ε < ∫ v, f v * ψ v := by
  let L := fun v => log (f v/g v)
  let Q := fun (n : ℕ) v => min (n:ℝ) (L v)
  have hu (n) : Test (Q n) ((n:ℝ)+|c|) := by
    refine ⟨measurable_const.min (hm.div hg).log,by positivity,fun v => abs_le.mpr ⟨?_,?_⟩⟩
    · exact le_min (by linarith [abs_nonneg c,Nat.cast_nonneg (α := ℝ) n])
        ((show -((n:ℝ)+|c|) ≤ c by linarith [neg_le_abs c,Nat.cast_nonneg (α := ℝ) n]).trans (hb v))
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have hh : Tendsto (fun n => ∫ v, f v * Q n v) atTop (𝓝 (velocityEntropy f g)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n => ((hu n).int hf.integrable).1)
      hi.norm (fun n => ae_of_all _ fun v => ?_) (ae_of_all _ fun v => ?_)
    · simp only [Q,L,norm_mul,Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨le_min ?_ (neg_abs_le _),?_⟩) (abs_nonneg _)
      · exact (neg_nonpos.mpr (abs_nonneg _)).trans (Nat.cast_nonneg _)
      exact (min_le_right _ _).trans (le_abs_self _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L v))] with n hn
    simp only [Q,min_eq_right hn,L]
  obtain ⟨n,hn⟩ := (hh.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  exact ⟨_,_,hu n,fun _ => min_le_right _ _,hn⟩

end Continuation.PairLimit
end FengWangKac.Boltzmann
