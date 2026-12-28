import FengWangKac.BoltzmannSphereTimeTest
import FengWangKac.BoltzmannSphereChain

/-! # Integrated entropy identity without temporal or spatial differentiability -/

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

theorem entropy_balance (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff sphereRate u T)
    (hg : TwoGaussians g c C a A) (hp : PositiveDensity g) (hm : Measurable g)
    (he : Equilibrium g) :
    IntervalIntegrable (fun s => spending (u s)) volume 0 T ∧
    velocityEntropy (u T) g = velocityEntropy (u 0) g + ∫ s in (0:ℝ)..T, spending (u s) := by
  let q := fun s => logGap (u s) g
  have hq' : Measurable (Function.uncurry q) :=
    hu.measurable.log.sub (hm.log.comp measurable_snd)
  have hi : ∀ᵐ v ∂volume, ell (u T v) (g v) - ell (u 0 v) (g v) =
      ∫ s in (0:ℝ)..T, q s v * Q sphereRate (u s) (u s) v := by
    filter_upwards [hq] with v hv
    exact ell_chain (H := fun s => u s v) hu.time
      (hu.hard_interval hardSphere_cutoff zero_lt_one le_rfl v) hv
      (fun _ hs => (hu.bounds _ hs).pos v) (hp.pos v)
  obtain ⟨hint,heq⟩ := time_identity hu hq'
    (fun s hs => gap_test (hu.bounds _ hs) hg (hu.slice s) hm) hi
  have hgap : EqOn (fun s => ∫ v, q s v * Q sphereRate (u s) (u s) v)
      (fun s => spending (u s)) (uIcc 0 T) := by
    rw [uIcc_of_le hu.time]
    intro s hs
    exact gap_dissipation (hu.bounds _ hs) hg (hu.slice s) hm (hu.density _ hs) hp he
  have ht := right_mem_Icc.mpr hu.time
  have hz := left_mem_Icc.mpr hu.time
  rw [integral_sub (ell_int (hu.bounds _ ht) hg (hu.density _ ht) hp)
      (ell_int (hu.bounds _ hz) hg (hu.density _ hz) hp),
    ell_eq (hu.bounds _ ht) hg (hu.density _ ht) hp,
    ell_eq (hu.bounds _ hz) hg (hu.density _ hz) hp,intervalIntegral.integral_congr hgap] at heq
  exact ⟨hint.congr (hgap.mono uIoc_subset_uIcc),sub_eq_iff_eq_add'.mp heq⟩

end HardRelaxation

end FengWangKac.Boltzmann
