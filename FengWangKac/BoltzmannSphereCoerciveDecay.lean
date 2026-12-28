import FengWangKac.BoltzmannSphereGronwall
import FengWangKac.BoltzmannSphereBalance
import FengWangKac.BoltzmannSphereMoments

/-! # From the static hard sphere inequality to exponential entropy decay -/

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

theorem decay_estimate (hu : GlobalReference sphereRate u c C a A)
    (hg : TwoGaussians g c C a A) (hp : PositiveDensity g) (hm : Measurable g)
    (he : Equilibrium g) (hs : SameMoments (u 0) g) :
    ∃ δ > (0:ℝ), ∀ t, 0 ≤ t →
      velocityEntropy (u t) g ≤ velocityEntropy (u 0) g * exp (-δ*t) := by
  obtain ⟨K,hK,hc⟩ := coercivity hg hm he
  let δ := (16*π)⁻¹ * K⁻¹
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,fun T hT => ?_⟩
  have hb (s : ℝ) (h : 0 ≤ s) :=
    entropy_balance (hu.curve s h) (hu.equation s h) hg hp hm he
  have hf := hu.curve T hT
  refine decay_primitive (H := fun s => velocityEntropy (u s) g) hT hδ
    (fun s h => kl_nonneg (hf.bounds _ h) hg (hf.density _ h) hp)
    (hb T hT).1 (fun s h => (hb s h.1).2) ?_
  intro s h
  have hz := moments_eq (hu.curve s h.1) (hu.equation s h.1)
  have hs' : SameMoments (u s) g := ⟨hz.mass.trans hs.mass,
    fun w => (hz.momentum w).trans (hs.momentum w),hz.energy.trans hs.energy⟩
  have hv := (kl_le (hf.bounds _ h) hg (hf.density _ h) hp).trans
    (hc (hf.bounds _ h) (hf.density _ h) (hf.slice s) hs')
  change -(16*π)⁻¹ * production (u s) ≤ -((16*π)⁻¹ * K⁻¹) * velocityEntropy (u s) g
  rw [neg_mul,neg_mul,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ hK).mpr hv) (by positivity)

end HardRelaxation

end FengWangKac.Boltzmann
