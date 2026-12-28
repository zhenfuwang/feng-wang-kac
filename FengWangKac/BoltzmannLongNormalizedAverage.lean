import FengWangKac.BoltzmannLongWeighted

/-! # Normalization and the time-averaged theorem of Carlen, Carvalho and Lu -/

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

/-- The external time-averaged convergence input, Theorem 1(II) of Carlen,
Carvalho and Lu specialized to dimension three, moment six, and the weak
solutions satisfying both forms of the collision identity. -/
def AveragingTheorem : Prop :=
  ∀ (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ), MildKernel b γ →
    EntropyFlow b γ u → SameMoments (u 0) (thermal 1 0) →
    2+|γ| < (6:ℝ) → Integrable (fun v => bracket v^6 * u 0 v) →
    WeightedAverage u (thermal 1 0)

theorem normalized_average (ha : AveragingTheorem) (hu : Regular b γ u)
    (hf : LogSlice (u 0) c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hr : 0 < r) (hh : r^2 = heat (u 0)) :
    Averaged (rescaledFlow (bulk (u 0)) r u) (thermal 1 0) := by
  have hv := affine_regular hu hr (bulk (u 0))
  have hd := Real.rpow_pos_of_pos hr γ
  have hm := scaled_mild (mild_kernel hb hγ) hd
  have hw := entropy_flow hv (scaled_folded hb.folded hd) hγ
  obtain ⟨hs,hi⟩ := sixth_moment hv hγ
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary one_pos 0
  exact (ha _ _ _ hm hw (normalized_moments hr hf hh) hs hi).averaged hv hg

theorem averaged_equilibrium (ha : AveragingTheorem) (hu : Regular b γ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) :
    Averaged u (equilibriumDensity (u 0)) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  have hr := Real.sqrt_pos.mpr (heat_pos hf)
  have hh := Real.sq_sqrt (heat_pos hf).le
  have h := normalized_average ha hu hf hb hγ hr hh
  rw [← rescale_thermal hr (bulk (u 0))] at h
  simpa only [Averaged,rescaledFlow,rescale_distance hr,hh,equilibriumDensity] using h

end LongTime

end FengWangKac.Boltzmann
