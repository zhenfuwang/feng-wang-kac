import FengWangKac.BoltzmannTerminalPropagation
import FengWangKac.BoltzmannHSUpBranch
import FengWangKac.BoltzmannRepresentative

/-! # Entropy convergence to an arbitrary frozen reference during the classical lifespan -/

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

open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}

theorem finite_before (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hs : Solvable b γ f s) :
    ∃ K > 0, ∀ n, 2 ≤ n →
      FiniteRate (particles hf hb.folded hγ n) (version P φ) s (K*(1+log (n:ℝ))^4/n) := by
  obtain ⟨q,_,_,_,_,_,hi,hq⟩ := hs
  obtain ⟨K,hK,h'⟩ := hq.logarithmic_rate hγ hb
  refine ⟨K,hK,fun n hn => ?_⟩
  have he : FiniteRate (particles hf hb.folded hγ n) q s (K*(1+log (n:ℝ))^4/n) := by
    subst f
    rw [particles,dif_pos hn,funext (hf.datum.solution_independent hq.initial.datum hn
      hb.folded hγ.nonpos)]
    exact (h' hn).2
  refine finite_rate hq.time (fun t ht => (law hf hb.folded hγ hn ht.1).symmetric)
    (fun t ht => version_density hP ht.1) (fun t ht => ?_)
  have ha := (version_limit hP).agreement hq hi ht
  exact ⟨tensor_pair_congr (he.finite t ht) ha.symm,
    (tensor_entropy_congr _ ha).trans_le (he.pointwise t ht)⟩

theorem before (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hs : Solvable b γ f s)
    (hg : RegularSlice g a' m L') :
    Tendsto (fun n => stationaryAt (particles hf hb.folded hγ) g n s) atTop
      (𝓝 (velocityEntropy (version P φ s) g)) := by
  let Z := particles hf hb.folded hγ
  let w := version P φ
  obtain ⟨K,_,he⟩ := finite_before hP hf hb hγ hs
  obtain ⟨q,_,_,_,_,_,hi,hq⟩ := hs
  have hz := right_mem_Icc.mpr hq.time
  have hh : Tendsto (fun n => entropyAt Z w n s) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (log_vanish K)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact ((he n hn).finite s hz).entropy_nonneg
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (he n hn).pointwise s hz
  have h := hq.slice _ hz
  have ha := (version_limit hP).agreement hq hi hz
  have heq : velocityEntropy (w s) g = velocityEntropy (q s) g := by
    refine integral_congr_ae ?_
    filter_upwards [ha] with v hv
    simp only [w,hv]
  obtain ⟨B,_,hk⟩ := fixed_error h.density hg.density h.datum (floor_of_bounds hg.bounds)
  have hv : Tendsto (fun n => stationaryAt Z g n s - entropyAt Z w n s -
      velocityEntropy (w s) g) atTop (𝓝 0) := by
    have ht := hh.sqrt.const_mul B
    rw [sqrt_zero,mul_zero] at ht
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_ge_atTop 2,hh.eventually (Iic_mem_nhds zero_lt_one)] with n hn hn'
    have hx := (law hf hb.folded hγ hn hq.time).entropy_reference
      hf.bounds.upper_pos hf.bounds.decay hg.density hg.bounds
    have hw : entropyAt Z w n s = normalizedEntropy (Z n s) (tensorDensity (q s)) :=
      tensor_entropy_congr _ ha
    rw [heq,hw]
    exact hk (n := n) (by omega) _ (tensor_pair_congr ((he n hn).finite s hz) ha) hx
      (hw.symm.trans_le hn')
  simpa only [sub_add_cancel,zero_add,add_zero] using
    (hv.add_const (velocityEntropy (w s) g)).add hh

end Continuation.Terminal
end FengWangKac.Boltzmann
