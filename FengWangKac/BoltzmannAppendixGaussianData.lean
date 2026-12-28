import FengWangKac.BoltzmannAppendixPhysicalStop

/-! # Choosing common initial constants for both regularization parameters -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def initialSize (C a : ℝ) :=
  max (startPrice C (a/2)) (startPrice C (a/2) * ∫ v, tail 8 v)

theorem initialSize_pos (C a : ℝ) : 0 < initialSize C a :=
  (startPrice_pos _ _).trans_le (le_max_left _ _)

theorem mixture_range (hf : Datum f C a L) (hb : C < B) :
    ∃ δ₀ ∈ Ioc (0:ℝ) (1/2), ∀ s ∈ Ioc (0:ℝ) 1, ∀ δ ∈ Ioc (0:ℝ) δ₀,
      ∀ v, approximation f s δ v < B := by
  have hc := hf.amplitude
  have hp := tailScale_pos zero_le_one
  have hd : 0 < C + tailScale 1 := by positivity
  have hB := sub_pos.mpr hb
  refine ⟨min (1/2) ((B-C)/2/(C+tailScale 1)),⟨by positivity,min_le_left _ _⟩,
    fun s hs δ he v => ?_⟩
  have hl := (le_div_iff₀ hd).mp (he.2.trans (min_le_right _ _))
  have hu := (hf.upper v).trans (bell_cap hc.le hf.decay.le v)
  have hi := (abs_le.mp (approximation_uniform hf (Ioc_subset_Icc_self hs) he.1.le v)).2
  linarith only [hi,hu,hl,hb]

theorem initial_size_bounds (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1) (ha : s ≤ a/2)
    (he : δ ∈ Ioc (0:ℝ) (1/2)) :
    (∀ v, profile s (approximation f s δ) v ≤ initialSize C a) ∧
    weightedMass s (approximation f s δ) ≤ initialSize C a := by
  have hδ : δ ∈ Icc (0:ℝ) 1 := ⟨he.1.le,by linarith only [he.2]⟩
  have h₀ := half_pos hf.decay
  have h₁ : s ≤ a - a/2 := by linarith only [ha]
  exact ⟨fun v => (initial_cap hf hs h₀ h₁ hδ v).trans (le_max_left _ _),
    (initial_mass hf hs h₀ h₁ hδ).le.trans (le_max_right _ _)⟩

theorem Stopped.gaussians {b₀ : Angular} (h : Stopped b γ u T t s B K)
    (hb : b.Folded) (hdom : angleMeasure b ≤ angleMeasure b₀)
    (hc : 0 < c) (ha : 0 < A) (hi : ∀ v, bell c A v ≤ u 0 v)
    (hr : r ∈ Icc (0:ℝ) t) :
    TwoGaussians (u r) (amplitude c (Decay.loss b₀ γ B A+1) T) K s A := by
  have he := (h.budget r hr).1
  refine ⟨amplitude_pos hc _ _,(h.orbit.profile_pos _ hr 0).trans_le (he 0),
    h.orbit.parameter,ha,h.orbit.gaussian_lower hb hdom h.cap hc ha hi h.time.2 hr,fun v => ?_⟩
  exact (profile_equation s (u r) v).symm.trans_le
    ((mul_le_mul_of_nonneg_left (he v) (exp_pos _).le).trans_eq (mul_comm _ _))

end Regularized
end Appendix

end FengWangKac.Boltzmann
