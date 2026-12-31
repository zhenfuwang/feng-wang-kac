import FengWangKac.BoltzmannHSUcHessian

/-! # Pointwise convergence of both Fréchet derivatives for stopped tilted solutions -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

variable {flows : ℕ → ℝ → Velocity → ℝ} {stops : ℕ → ℝ} {rates : ℕ → Angular}
variable {seq : ℕ → Velocity → ℝ} {S : Set (Velocity → ℝ)}
variable {r d : ℕ → ℝ} {C' a' L' : ℝ}

/-- Pointwise convergence, in the operator norms for both derivatives. -/
structure SecondLimit (seq : ℕ → Velocity → ℝ) (f : Velocity → ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  smooth_seq : ∀ n, ContDiff ℝ 2 (seq n)
  value : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))
  first : ∀ v, Tendsto (fun n => fderiv ℝ (seq n) v) atTop (𝓝 (fderiv ℝ f v))
  second : ∀ v, Tendsto (fun n => fderiv ℝ (fderiv ℝ (seq n)) v) atTop
    (𝓝 (fderiv ℝ (fderiv ℝ f) v))

theorem UniformMixed.secondLimit (hS : UniformMixed S) (hs : ∀ n, seq n ∈ S)
    (hi : ∀ n, LogSlice (seq n) c C a A L)
    (ht : ∀ v, Tendsto (fun n => seq n v) atTop (𝓝 (f v))) :
    SecondLimit seq f :=
  ⟨(hS.limit hs ht).smooth (slice_c1 (slice_limit hi ht)),
    fun n => (hS.member (hs n)).smooth (slice_c1 (hi n)),ht,
    slice_derivative_limit hi ht,hS.hessian hs hi ht⟩

theorem frozen_limit (hb : FirstMoment b) (hγ : VerySoft γ)
    (hS : UniformMixed S) (hr : ∀ n, Below (rates n) b)
    (hw : ∀ n, Window (full (rates n) γ) (flows n) (stops n) c C a A L)
    (hi : ∀ n, flows n 0 ∈ S) (ht : ∀ n, stops n ≤ T)
    (h : Converges flows stops u) (t : ℝ) :
    SecondLimit (fun n => extended flows stops n t) (u t) :=
  (hS.windows hb hγ T c C a A L).secondLimit
    (fun n => ⟨rates n,flows n,stops n,t,hr n,hw n,hi n,ht n,rfl⟩)
    (fun n => (hw n).frozen_slice t) (h t)

theorem tilted_limit (hf : Datum f C' a' L') (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hν : ν₀ < 1) (hs : s ∈ Ioc (0:ℝ) 1)
    (he : ∀ n, 0 < r n) (hd : ∀ n, d n ∈ Icc (0:ℝ) 1)
    (hw : ∀ n, Window (full (tilted b (π/2) hb.exponent.1 (he n)) γ)
      (flows n) (stops n) c C a A L)
    (hi : ∀ n, flows n 0 = approximation f s (d n)) (ht : ∀ n, stops n ≤ T)
    (h : Converges flows stops u) (t : ℝ) :
    SecondLimit (fun n => extended flows stops n t) (u t) :=
  frozen_limit (firstMoment hb hν) hγ (approximations hf hs)
    (fun n => Below.tilt hb.folded hb.exponent.1 (he n)) hw
    (fun n => ⟨d n,hd n,hi n⟩) ht h t

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
