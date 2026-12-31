import FengWangKac.BoltzmannHSUlExceptional
import FengWangKac.BoltzmannHSLmGlobal

/-! # Global weak evolution with a small closed set of possibly unbounded times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
open Viscosity

/-- The essential velocity bound is uniform on a full neighborhood of
the time, allowing the velocity null set to depend on the time. -/
def LocallyBounded (u : ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ M > (0:ℝ), ∀ s ∈ Metric.ball t δ, ∀ᵐ v, u s v ≤ M

theorem local_bound {S : Viscosity.Scheme b γ f} {φ : ℕ → ℕ}
    (h : S.Limit φ u) (ht : 0 < t) (he : ¬ Burst (S.path ∘ φ) t) : LocallyBounded u t := by
  obtain ⟨δ,hδ,M,hM,ψ,hψ,hb⟩ := not_burst he
  refine ⟨min δ t,lt_min hδ ht,M,hM,fun s hs => ?_⟩
  have hi := (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)
  rw [Real.dist_eq,abs_lt] at hi
  have hp : 0 ≤ s := by linarith only [hi.1]
  filter_upwards [h.pointwise s hp] with v hv
  exact le_of_tendsto' (hv.comp hψ.tendsto_atTop) fun n =>
    hb n s ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)) v

theorem weak_region (H : Balance γ ν₀ σ k)
    (hb : PowerAngles b β ν₀ (π/2) l D) {S : Viscosity.Scheme b γ f}
    {φ : ℕ → ℕ} (h : S.Limit φ u) :
    ∃ E : Set ℝ, IsClosed E ∧ volume (E ∩ Ioi 0) = 0 ∧
      dimH (E ∩ Ioi 0) ≤ ENNReal.ofReal (σ/ν₀) ∧
      ∀ t > 0, t ∉ E → LocallyBounded u t := by
  let E := {t | Burst (S.path ∘ φ) t}
  have he : E ∩ Ioi 0 = {t | 0 < t ∧ Burst (S.path ∘ φ) t} := by
    ext
    exact and_comm
  exact ⟨E,closed_burst _,he ▸ scheme_null H hb S φ,he ▸ scheme_dimension H hb S φ,
    fun _ ht h₀ => local_bound h ht h₀⟩

/-- For -2-2ν < γ < -2-ν, the global solution is locally bounded
outside a closed positive-time exceptional set of dimension at most
(-2-γ-ν)/ν. -/
theorem global_partial (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) :
    ∃ u, WeakSolution b γ f u ∧
      ∃ E : Set ℝ, IsClosed E ∧ volume (E ∩ Ioi 0) = 0 ∧
        dimH (E ∩ Ioi 0) ≤ ENNReal.ofReal ((-2-γ-ν₀)/ν₀) ∧
        ∀ t > 0, t ∉ E → LocallyBounded u t := by
  obtain ⟨σ,k,H⟩ := Balance.make hγ hc he
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc.le
  obtain ⟨φ,u,h⟩ := S.limit_exists
  rw [show -2-γ-ν₀ = σ by linarith [H.sum]]
  exact ⟨u,h.solution,weak_region H hb h⟩

end FengWangKac.Boltzmann.Continuation.Partial
