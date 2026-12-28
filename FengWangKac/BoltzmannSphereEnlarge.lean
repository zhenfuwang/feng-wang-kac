import FengWangKac.BoltzmannSphereExponential

/-! # Enlarging the Gaussian bounds to include the matching equilibrium -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem gaussian_enlarge (hf : TwoGaussians f c C a A)
    (hc : 0 < c') (ha : 0 < a') (hl : c' ≤ c) (hu : C ≤ C')
    (hs : a' ≤ a) (hb : A ≤ A') : TwoGaussians f c' C' a' A' :=
  ⟨hc,hf.upper_pos.trans_le hu,ha,hf.exponent.trans_le hb,
    fun v => (bell_order hf.lower_pos.le hl hb v).trans (hf.lower v),
    fun v => (hf.upper v).trans (bell_order (hf.upper_pos.trans_le hu).le hu hs v)⟩

theorem exponential_common (hu : GlobalReference sphereRate u c C a A)
    (hg : TwoGaussians g c' C' a' A') (hp : PositiveDensity g) (hm : Measurable g)
    (he : Equilibrium g) (hs : SameMoments (u 0) g) :
    ∃ δ > (0:ℝ), (∀ t, 0 ≤ t →
      velocityEntropy (u t) g ≤ velocityEntropy (u 0) g * exp (-δ*t)) ∧
      ExponentialRelaxation u g c' C' a' A' (√(2 * velocityEntropy (u 0) g)) (δ/2) := by
  have h₀ := (hu.curve 0 le_rfl).bounds _ (left_mem_Icc.mpr le_rfl)
  have hl := lt_min h₀.lower_pos hg.lower_pos
  have ha := lt_min h₀.decay hg.decay
  have hv : GlobalReference sphereRate u (min c c') (max C C') (min a a') (max A A') := by
    refine ⟨fun T hT => ?_,hu.equation⟩
    have hf := hu.curve T hT
    exact ⟨hT,hf.measurable,hf.density,fun s h => gaussian_enlarge (hf.bounds _ h) hl ha
      (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (le_max_left _ _)⟩
  obtain ⟨δ,hδ,hd,hr⟩ := exponential hv (gaussian_enlarge hg hl ha
    (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)) hp hm he hs
  exact ⟨δ,hδ,hd,he,hp,hm,hg,hr.amplitude,hr.rate,hr.distance⟩

end HardRelaxation

end FengWangKac.Boltzmann
