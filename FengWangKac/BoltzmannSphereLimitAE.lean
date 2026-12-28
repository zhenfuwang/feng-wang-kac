import FengWangKac.BoltzmannSphereMaxwellian

/-! # The hard sphere limit under almost everywhere Gaussian bounds -/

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

theorem equilibrium_congr (h : f =ᵐ[volume] g) :
    heat f = heat g ∧ equilibriumDensity f = equilibriumDensity g := by
  have hm : bulk f = bulk g := by
    apply integral_congr_ae
    filter_upwards [h] with v hv
    rw [hv]
  have hk : LongTime.kinetic f = LongTime.kinetic g := by
    apply integral_congr_ae
    filter_upwards [h] with v hv
    rw [hv]
  have ht : heat f = heat g := by rw [heat,heat,hm,hk]
  exact ⟨ht,by rw [equilibriumDensity,equilibriumDensity,ht,hm]⟩

theorem kl_congr (h : f =ᵐ[volume] g) (ψ : Velocity → ℝ) :
    velocityEntropy f ψ = velocityEntropy g ψ := by
  apply integral_congr_ae
  filter_upwards [h] with v hv
  rw [hv]

theorem MaxwellianLimit.congr (hu : MaxwellianLimit u)
    (h : ∀ t, 0 ≤ t → u t =ᵐ[volume] q t) : MaxwellianLimit q := by
  have h₀ := h 0 le_rfl
  obtain ⟨ht,he⟩ := equilibrium_congr h₀
  obtain ⟨hp,δ,hδ,hd,c,C,a,A,hr⟩ := hu
  unfold MaxwellianLimit
  dsimp only
  rw [← ht,← he,← kl_congr h₀]
  refine ⟨hp,δ,hδ,fun t hT => ?_,c,C,a,A,hr.congr h⟩
  rw [← kl_congr (h t hT)]
  exact hd t hT

theorem limit_ae (h : GaussianBoundsAE u c C a A)
    (hq : ∀ T, 0 ≤ T → SolvesCutoff sphereRate u T) : MaxwellianLimit u :=
  (maxwellian_limit (h.reference hq hardSphere_cutoff zero_lt_one le_rfl)).congr
    (fun _ ht => (h.eq_ae ht).symm)

end HardRelaxation

end FengWangKac.Boltzmann
