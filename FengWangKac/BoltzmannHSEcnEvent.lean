import FengWangKac.BoltzmannHSEcmReserve

/-! # Far-field integrals under the original collision law -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
theorem full_identity (b : Angular) (γ : ℝ) (f ψ : Velocity → ℝ)
    (x : Velocity) (e : Event) :
    full b γ e * (product f f e.1 * move ψ x e.1 e.2) = eventsTest b γ ψ f x e := by
  rw [eventsTest,action_eq]
  exact mul_left_comm _ _ _

theorem along (b : Angular) (γ : ℝ) (f ψ : Velocity → ℝ) (x w : Velocity) :
    (∫ v, tested b γ ψ f x (v,w)) = f w * unrestricted b γ ψ f x w := by
  rw [unrestricted,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  unfold tested product
  dsimp only
  ring

theorem outer_int
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law) :
    Integrable (fun w => f w * unrestricted b γ ψ f x w) := by
  have hi' : Integrable
      (fun e : Event => full b γ e * (product f f e.1 * move ψ x e.1 e.2)) events :=
    (full b γ).pair.law_integrable.mp hi
  simp_rw [full_identity] at hi'
  simp_rw [← along,fun p => tested_eq b γ ψ f x p]
  exact hi'.integral_prod_left.integral_prod_right

theorem outer_eq
    (hi : Integrable (fun e : Event => product f f e.1 * move ψ x e.1 e.2) (full b γ).law)
    (d : ℝ) :
    (∫ e in {e : Event | d < ‖x-e.1.2‖}, product f f e.1 * move ψ x e.1 e.2 ∂(full b γ).law) =
      ∫ w in (closedBall x d)ᶜ, f w * unrestricted b γ ψ f x w := by
  let F := fun e : Event => product f f e.1 * move ψ x e.1 e.2
  let E := {e : Event | d < ‖x-e.1.2‖}
  have hm : MeasurableSet E := measurableSet_lt measurable_const
    (measurable_const.sub measurable_fst.snd).norm
  have hj : Integrable (fun e : Event => full b γ e * E.indicator F e) events :=
    (full b γ).pair.law_integrable.mp (hi.indicator hm)
  have he : (∫ e, E.indicator F e ∂(full b γ).law) =
      ∫ e, full b γ e * E.indicator F e ∂events :=
    (full b γ).pair.law_integral _
  rw [← integral_indicator hm,he,integral_prod _ hj,
    ← integral_indicator measurableSet_closedBall.compl]
  refine (integral_prod_symm _ hj.integral_prod_left).trans ?_
  apply integral_congr_ae
  filter_upwards with w
  by_cases hw : d < ‖x-w‖
  · have h (v : Velocity) (σ : Direction) : ((v,w),σ) ∈ E := hw
    have hm' : w ∈ (closedBall x d)ᶜ := by
      rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm]; exact not_le.mpr hw
    rw [indicator_of_mem hm',← along]
    simp_rw [fun v σ => indicator_of_mem (h v σ) F]
    apply integral_congr_ae
    filter_upwards with v
    rw [tested_eq]
    exact integral_congr_ae (ae_of_all _ fun σ => full_identity b γ f ψ x ((v,w),σ))
  have h (v : Velocity) (σ : Direction) : ((v,w),σ) ∉ E := hw
  have hm' : w ∉ (closedBall x d)ᶜ := by
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm]; exact not_not.mpr (le_of_not_gt hw)
  rw [indicator_of_notMem hm']
  simp_rw [fun v σ => indicator_of_notMem (h v σ) F,mul_zero,integral_zero]

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
