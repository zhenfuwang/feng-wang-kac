import FengWangKac.BoltzmannLongAverage

/-! # Continuum relaxation from conserved moments, cubic control and the averaged theorem -/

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

def CubicBound (u : ℝ → Velocity → ℝ) (B : ℝ) :=
  ∀ t, 1 ≤ t → Expected volume (fun v => u t v ^ 3) B

def Conserved (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) :=
  ∀ t, 0 ≤ t → SameMoments (u t) g

theorem sequence_relaxation (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hτ : 0 < τ) (hs : Conserved u (thermal τ w)) (hB : CubicBound u B)
    {times : ℕ → ℝ} (ht : Tendsto times atTop atTop)
    (hh : Tendsto (fun i => velocityL1 (u (times i)) (thermal τ w)) atTop (𝓝 0)) :
    Relaxes u (thermal τ w) := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ w
  have hg' := (hh.const_mul (entropyCost (thermal τ w) B)).sqrt
  rw [mul_zero,sqrt_zero] at hg'
  apply relaxes hu hg
  apply entropy_limit hu hb hγ hg ht
  refine squeeze_zero' ?_ ?_ hg'
  · filter_upwards [ht.eventually (eventually_ge_atTop 0)] with j hj
    exact entropy_nonneg hu hb hγ hg hj
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with j hj
  have hj' := zero_le_one.trans hj
  obtain ⟨_,_,_,_,_,h⟩ := hu.slice hj'
  exact entropy_by_distance h.density hg.density h.bounds hg.bounds
    (log_balance hτ h.density h.bounds (hs _ hj')) (hB _ hj)

theorem continuum_relaxation (hu : Regular b γ u) (hb : PowerAngles b β ν₀ θ l D)
    (hγ : VerySoft γ) (hτ : 0 < τ) (hs : Conserved u (thermal τ w)) (hB : CubicBound u B)
    (ha : Averaged u (thermal τ w)) : Relaxes u (thermal τ w) := by
  obtain ⟨_,ht,hh⟩ := ha.sequence hu (thermal_density hτ w)
  exact sequence_relaxation hu hb hγ hτ hs hB ht hh

theorem chaos_of_floor (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hτ : 0 < τ)
    (hs : Conserved u (thermal τ w)) (hB : CubicBound u B)
    (ha : Averaged u (thermal τ w)) (hl : UniformFloor u) :
    let Z := particles hf hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧ UniformChaos Z u := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ w
  exact transfer hu hf hb hγ hg (continuum_relaxation hu hb hγ hτ hs hB ha) hl

end LongTime

end FengWangKac.Boltzmann
