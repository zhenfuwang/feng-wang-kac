import FengWangKac.BoltzmannTerminalSlice

/-! # Entropy convergence along time slices of a viscosity trajectory -/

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

theorem entropy_trace (hP : P.Limit φ u)
    (ht : ∀ n, 0 ≤ times n) (hT : 0 ≤ T)
    (he : ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v))) :
    Tendsto (fun n => boltzmannEntropy (u (times n))) atTop (𝓝 (boltzmannEntropy (u T))) := by
  obtain ⟨M,_,hm⟩ := hP.moment 4 (by decide)
  let V := fun n => u (times n)
  have hp (n) : Density (V n) := hP.density _ (ht n)
  have hf := hP.density T hT
  suffices h : Transfer volume (fun n v => V n v + Viscosity.veil v)
      (fun n v => V n v ^ 3 + bracket v^4 * V n v)
      (fun n v => log (V n v)*V n v)
      (fun v => u T v + Viscosity.veil v) (fun v => u T v ^ 3 + bracket v^4 * u T v)
      (fun v => log (u T v)*u T v)
      (1 + ∫ v, Viscosity.veil v) (Fisher.cubicCap f + M) from h.integral_limit
  refine ⟨fun n => (hp n).integrable.add'' Viscosity.veil_int,?_,
    fun n => (hP.cubic (ht n)).add (hm _ (ht n)),?_,fun n => (hP.boltzmann (ht n)).1,
    fun ε hε => ⟨_,fun n v => Viscosity.entropy_price hε ((hp n).nonneg v) v⟩,?_,
    hf.integrable.add'' Viscosity.veil_int,?_⟩
  · intro n
    rw [integral_add (hp n).integrable Viscosity.veil_int,(hp n).mass]
  · intro n v
    have hv := (hp n).nonneg v
    positivity
  · filter_upwards [he] with v hv
    exact ⟨hv.add_const _,(hv.pow 3).add (hv.const_mul _),(Viscosity.entropy_continuous _).tendsto.comp hv⟩
  rw [integral_add hf.integrable Viscosity.veil_int,hf.mass]

theorem log_test (hg : RegularSlice g a m L) :
    ∃ K, QuadraticTest (fun v => log (g v)) K := by
  obtain ⟨K,hK⟩ := Viscosity.thermal_test hg.temperature 0
  let U := max |log m| |log L|
  have hU : 0 ≤ U := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨K+U,hg.continuous.measurable.log,add_nonneg hK.nonneg hU,fun v => ?_⟩
  rw [hg.factor v,log_mul ((thermal_density hg.temperature 0).pos v).ne'
    (hg.profile_pos v).ne',add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hK.bound v) ?_)
  rw [Real.norm_eq_abs]
  exact (Boltzmann.log_bound hg.floor (show relativeProfile a g v ∈ Icc m L from
    ⟨hg.lower v,hg.upper v⟩)).trans (le_mul_of_one_le_right hU
      (le_add_of_nonneg_right (sq_nonneg _)))

theorem quadratic_trace (hP : P.Limit φ u)
    (ht : ∀ n, 0 ≤ times n) (hT : 0 ≤ T)
    (he : ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v)))
    (hp : QuadraticTest ψ K) :
    Tendsto (fun n => ∫ v, ψ v * u (times n) v) atTop (𝓝 (∫ v, ψ v * u T v)) := by
  obtain ⟨M,_,hM⟩ := hP.moment 4 (by decide)
  have hb (n : ℕ) : Expected volume (fun v => ψ v ^ 2 * u (times n) v) (K^2*M) := by
    have hx := hP.density _ (ht n)
    refine ((hM _ (ht n)).scale (sq_nonneg K)).mono
      ((hp.measurable.pow_const _).mul hx.measurable)
      (fun v => mul_nonneg (sq_nonneg _) (hx.nonneg v)) (fun v => ?_)
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hp.bound v) 2
    rw [Real.norm_eq_abs,sq_abs,mul_pow] at hh
    rw [Relaxation.weight,← mul_assoc,show 4 = 2*2 by decide,pow_mul,bracket_sq]
    exact mul_le_mul_of_nonneg_right hh (hx.nonneg v)
  exact (test_limit (V := fun n => u (times n)) (H := fun _ => ψ)
    (fun n => (hP.density _ (ht n)).integrable) (fun n => (hP.density _ (ht n)).nonneg)
    (fun n => (hP.density _ (ht n)).mass) (hP.density _ hT).integrable (hP.density _ hT).mass
    he (fun _ => hp.measurable) (ae_of_all _ fun _ => tendsto_const_nhds) hb).2

theorem relative_trace (hP : P.Limit φ u)
    (ht : ∀ n, 0 ≤ times n) (hT : 0 ≤ T)
    (he : ∀ᵐ v ∂volume, Tendsto (fun n => u (times n) v) atTop (𝓝 (u T v)))
    (hg : RegularSlice g a m L) :
    Tendsto (fun n => velocityEntropy (u (times n)) g) atTop (𝓝 (velocityEntropy (u T) g)) := by
  obtain ⟨K,hK⟩ := log_test hg
  have hx (s : ℝ) (hs : 0 ≤ s) :=
    (Viscosity.relative_eq (hP.density s hs) hg.density (hP.boltzmann hs).1 (hP.quadratic hs hK).1).2
  rw [hx T hT]
  exact ((entropy_trace hP ht hT he).sub (quadratic_trace hP ht hT he hK)).congr'
    (Eventually.of_forall fun n => (hx _ (ht n)).symm)

end Continuation.Terminal
end FengWangKac.Boltzmann
